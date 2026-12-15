"""An ordinary and a closed-argument slot in §59. Single-level controls.
The finite template uses I and K. The proof enumerator is not simulated.
"""
from check import (ap, counts, fst, head_path, i, ident, k, k2, lam, normal,
                   omega, pair, parse, probes, shift, snd, spine, step, wh)
from fresh_gate import free, word
from shared_gate import enter, generators
from single_gate import guard, successor, zero


def label(q, raw, call, side):
    first, tail = generators(side)
    old = successor("t", side)
    new = f"(λx p y q.y t {ident} {side} (λj.j c d))"
    g = guard("t")
    out = f"({g} {ident} {fst})"

    def update(op, op2):
        assert op.count(old) == 2 and op.count(out) == 1
        app = f"({g} {op2} ({g} {ident} d))"
        value = f"(λj.j {ident} {op2} {app})"
        return op.replace(old, new).replace(out, f"({g} {ident} {value})")

    run = f"(λu w.u u w {zero} (a (λj.j c {raw} {call})) (w u w {zero}))"
    return f"(λa.{q} {run} {update(first, ident)} {update(tail, fst)})"


def body(q, raw, call):
    u, v = (label(q, raw, call, s) for s in (fst, snd))
    return f"(λd h.h c {u} {v})"


op = parse("λx c." + body(ident, "x", "(x (c d))"))
simple = parse("λr c." + body(ident, "(λe.r r e)", "(r r (c d))"))
s = (ap(simple, simple, 0),)
half = parse("λr c q." + body("q", "(λe.q r r e q)", "(q r r (c d) q)"))
p = (ap(i, half, half, 0, i),)


def standard():
    for name, x in probes(None, op):
        out = wh(x)
        h, args = spine(out[0][0][0])
        assert h == 0 and len(args) == 3 and args[0] == 2, name
        assert any(wh(ap(op, w)) == out for w in head_path(x, 24)), name
        counts["standard and diagonal probes"] += 1


def fields_at(answer, c):
    out = wh(answer)
    h, args = spine(out[0][0])
    assert h == 0 and args[0] == shift(c, 2)
    assert len(args) == 3
    return [enter(f[0], 3) for f in args[1:]]


def packet(stage):
    h, xs = spine(stage)
    assert h == xs[0] and len(xs) == 5 and xs[3][0] == 0
    p0, vs = spine(xs[3][1][0])
    assert p0 == 0 and len(vs) == 3
    return vs


def restore_print(t, reference):
    head, xs = spine(t)
    assert xs[3][0] == 0
    h, ps = spine(enter(xs[3][1], 6)[0])
    value, args = spine(enter(ps[-1], 5))
    assert ps[:2] == [i, reference] and value == reference
    assert len(args) == 1 and enter(args[0], 5) == ap(i, 3)
    ps[2] = ap(value, ap(i, 3))
    xs[3] = ap(0, (ap(h, *ps),))
    return ap(head, *xs)


def actual_link():
    # Expand the root on K and only the empty tail on I.
    for c in (i, 0, k, parse(omega)):
        first = fields_at(ap(op, k, c), c)
        last = fields_at(ap(op, i, c), c)
        for a, b in zip(first, last, strict=True):
            lhs = restore_print(enter(a, 5), i)
            fn, fields = spine(b)
            v, vs = enter(fields[4], 3)
            fields[4] = ap(restore_print(v, k), vs)
            rhs = ap(fn, *fields)
            assert (lhs == rhs) == (c == i)
            if c == i:
                counts["literal joins at I"] += 1
            else:
                assert packet(lhs)[0] == i
                assert packet(rhs)[0] == shift(c, 4)
                counts["wrong input controls"] += 1


def inspect():
    assert normal(half)
    for height in range(7):
        c = word(height)
        leaf = enter(ap(p, c), 4)
        assert leaf[1] == i and normal(leaf[0]) and free(leaf) == free(c)
        for x in (s, p, i, k, k2, parse(omega)):
            left = fields_at(ap(op, x, c), c)
            if x in (s, p):
                right = fields_at(ap(x, c), c)
            for j, a in enumerate(left):
                v = packet(a)
                assert v == [shift(c, 4), x, ap(x, ap(shift(c, 4), 3))]
                code = spine(a)[0]
                assert normal(code) and free(code) == free(shift(c, 3)) | {0, 2}
                moved = enter(a, 5)
                first, _ = spine(moved)[1][4]
                assert packet(first) == v
                ind = spine(first)[1][2]
                assert spine(ind[0][0][0][0])[1][-1] == shift(pair(shift(c, 3), 2), 4)
                counts["triples and stored arguments"] += 1
                if x in (s, p):
                    va = packet(right[j])
                    assert va[:2] == v[:2] and va[2] == step(v[2])
                    h, xs = spine(a)
                    xs[3] = ap(0, (ap(0, *va),))
                    assert ap(h, *xs) == right[j]
                    counts["old input matches"] += 1


if __name__ == "__main__":
    standard()
    actual_link()
    inspect()
    print(counts)
