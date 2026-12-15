"""Fresh arguments and a stream of functions, §53. Run with python3 -B.

Single-print fixture only. In particular no program decides beta equality.
"""
from functools import lru_cache
from check import (ap, counts, i, ident, k, k2, lam, normal, omega, pair, parse,
                   shift, spine, step, wh)
from fresh_gate import advance, f, free, initial_probes, reply, word
from shared_gate import enter

aux_code = "(λr c q b h.h c (q r r (c b) q))"
aux = parse(aux_code)
a = (ap(i, aux, aux, 0, i),)
successor = parse("λt c b h.h c (t (c b))")
cell = parse("λr v h.h v (r r (λc b h.h c (v (c b))))")
start = ap(cell, cell, a)
stored = f"(λe.q {aux_code} {aux_code} e q)"
next_tag = f"(λm.m {stored} v)"
rec = f"(q r r l {next_tag} (c b) q)"
engine = parse("λr l v c q." + reply("q", rec))


def child(c):
    return ap(shift(c, 2), 1)


@lru_cache(maxsize=128)
def gate(c):
    return enter(ap(a, c), 4)


def probe(t, j, c):
    for _ in range(j):
        t = ap(t, k2)
    return ap(t, k, c)


def read(t, c, budget=120):
    for h in range(16):
        while not lam(t):
            if t == gate(c):
                return h
            assert budget, "UNKNOWN: probe budget exhausted"
            t = step(t)
            budget -= 1
        op, args = spine(t[0][0])
        assert op == 0 and len(args) == 2 and args[0] == shift(c, 2)
        c = child(c)
        t = args[1]
    raise AssertionError("UNKNOWN: probe depth exhausted")


def iterates(t, length):
    yield t
    for _ in range(length):
        t = pair(a, t)
        yield t


def uses_all(t):
    if isinstance(t, int):
        return True
    return (not lam(t) or 0 in free(t[0])) and all(map(uses_all, t))


def probes_and_controls():
    assert normal(aux) and normal(engine)
    assert uses_all(gate(0))
    for length in (0, 2, 7):
        c = word(length)
        protected = gate(c)
        real = advance(c)
        assert normal(protected[0]) and protected[1] == i
        assert protected != real and free(protected) == free(real)
        assert [len(spine(step(r)[0][0])[1]) for r in (protected, real)] == [2, 3]
        for n, t in enumerate(iterates(start, 4)):
            for j in range(8):
                val = read(probe(t, j, c), c)
                assert val == max(0, j-n)
                counts["stream readings"] += 1
            # Arbitrary changes to a discarded operand do not change
            # these observations. A live hole in the small pure gate
            # would be a different test.
            for filler in (i, parse(omega), f):
                v = ap((shift(t, 1),), filler)
                assert read(probe(v, 6, c), c) == 6-n
                counts["discarded operands"] += 1


def y(b, t):
    return (ap(i, engine, engine, b, t, 0, i),)


def common():
    # A and J A have the same literal one-step expansion in the body.
    u = (step(gate(0)),)
    j = step(ap(successor, a))
    op, vs = spine(j[0][0][0])
    assert op == 0 and len(vs) == 2
    v = (((ap(0, vs[0], step(vs[1])),),),)
    assert v == u
    # Check Q(start) and start independently. Preserve the first A.
    q = pair(a, start)
    left = pair(a, ap(cell, cell, u))
    right = enter(start, 2)
    assert right == pair(a, ap(cell, cell, j))
    assert q == pair(a, ap(cell, cell, a))
    assert left == pair(a, ap(cell, cell, v))
    return left


def paths():
    joined = common()
    pending = set()
    for tag in (i, k, k2):
        for length in (0, 1, 4):
            c = word(length)
            for m, t in enumerate(iterates(start, 3)):
                left = ap(y(tag, t), c)
                for r, args in enumerate((1, 6, 5, 4, 3, 2, 1)):
                    h, vs = spine(left)
                    assert lam(h) and len(vs) == args
                    if r == 6:
                        assert vs == [i] and free(left) == free(c)
                        pending.add(left)
                    left = step(left)
                right = wh(ap(f, y(tag, t), c))
                def readout(u):
                    h, fs = spine(u[0][0])
                    assert h == 0 and fs[0] == shift(c, 2)
                    out = []
                    for field in fs[1:]:
                        code, vs = spine(enter(field[0], 3))
                        assert code == vs[0] and vs[3][0] == 0
                        out.append((code, vs[3][1]))
                    return out
                v = joined
                for _ in range(m):
                    v = pair(a, v)
                nc = ap(shift(c, 3), 2)
                if not m:
                    # Do the single movable auxiliary opening before
                    # duplication, in the one occurrence of A in t.
                    src = ap(y(tag, t), c)
                    changed = gate(0)
                    assert free(changed) == {0}
                    act = (step(changed),)
                    new_t = ap(cell, cell, act)
                    assert pair(a, new_t) == joined
                    updated = ap(y(tag, new_t), c)
                    assert src != updated
                    for _, entry in readout(wh(updated)):
                        assert entry == ap(i, engine, engine, tag, joined, nc, i)
                        counts["early common inputs"] += 1
                for (cl, l), (cr, r) in zip(readout(left), readout(right), strict=True):
                    assert cl == cr and r == ap(y(tag, t), nc)
                    assert l == ap(i, engine, engine, tag, pair(a, t), nc, i)
                    # The identical program and parameters are retained.
                    # Match the deep copy of Q(start) against start.
                    def replace(stream, depth):
                        if not depth:
                            assert stream in (pair(a, start), start)
                            return joined
                        k0, data = spine(stream[0])
                        assert k0 == 0 and data[0] == a
                        return pair(a, replace(data[1], depth-1))
                    for t0 in (l, step(r)):
                        hd, xs = spine(t0)
                        xs[3] = replace(xs[3], m)
                        assert ap(hd, *xs) == ap(i, engine, engine, tag, v, nc, i)
                    counts["matched fields"] += 1
    assert len(pending) == 36
    counts["pending forms"] += len(pending)


if __name__ == "__main__":
    initial_probes()
    probes_and_controls()
    paths()
    print(counts)
