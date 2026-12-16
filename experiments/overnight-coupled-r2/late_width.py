"""§81. Repeated use of an actual payload in a list proof.

The small decoder prints padded K at each root and tail. It does not
enumerate syntax. All label comparisons use the beta rule (97).
"""
from collections import Counter
from itertools import count

from box_words import number, plain, stats, words
from check import (ap, counts, fields, fst, i, ident, k, lam, normal,
                   head_path, pair, parse, probes, spine, step)
from direct_words import find, sides
from origin_cycles import at
from single_gate import guard, label, successor, zero
from swap_streams import tagged


def protect(s, copies):
    for _ in range(copies):
        s = f"({guard('t')} {ident} {s})"
    return s


def lab(q, x, side, copies):
    s = label(q, x, side)
    body = protect("j", copies)
    block = protect("(λj."+protect("(λl."+body+")", copies)+")", copies)
    old = f"({guard('t')} {ident} {fst})"
    assert s.count(old) == 6
    return s.replace(old, block)


def probe(copies):
    f = parse("λx h.h "+" ".join(lab(ident, "x", s, copies) for s in sides))
    for name, t in probes(None, f):
        assert any(fields(ap(f, u)) == fields(t) for u in head_path(t, 25)), name
        counts["standard and diagonal probes"] += 1
    return f


def top(w):
    return tuple(j for j in w if isinstance(j, int))


def redex(a, path=()):
    w, u = a
    if not isinstance(u, int):
        if not lam(u) and lam(u[0][1]):
            return path
        for i0, v in enumerate(u):
            p = redex(v, path+(i0,))
            if p is not None:
                return p
    return None


def whsteps(t, n, loc=()):
    for _ in range(n):
        path = loc
        v = at(t, loc)[1]
        while not lam(v[0][1]):
            path += (0,)
            v = v[0][1]
        t = tagged(t, path)
    return t


def padded(copies):
    # At the indicated stages inspect the literal redex at each node.
    for side in sides:
        for index in (zero, successor(zero, side)):
            term = lab(ident, "x", side, copies)
            opened = step(ap(parse("λx."+term), i))
            # The fourth operand in the first block wraps a new print.
            op, args = spine(opened[0])
            assert len(args) == 6 and op == i
            gen = args[0]
            stage = ap(gen, gen, args[2], parse(index), args[-2], args[-1])
            u = whsteps(number(stage, count()), 5)
            loc = (0, 1, 1)
            a = at(u, loc)
            # Check the decoded object with all node labels.
            budget = 80
            while (p := redex(a)) is not None:
                a = tagged(a, p)
                budget -= 1
                assert budget > 0
            assert plain(a) == k
            widths = [len(top(w)) for w in words(a)]
            assert len(widths) == 3 and min(widths) >= copies+1
            stats["padded nodes"] += len(widths)


def build(copies):
    def share(side):
        body = lab("q", "(q r r q)", side, copies)
        start = "(λa.q "
        run, _ = body[len(start):].split(f" {zero} (a (q r r q)) ")
        # At free q, replace its six arguments by the shared form.
        cuts, n = [], 0
        for j, c in enumerate(run):
            n += (c == "(")-(c == ")")
            if not n and c == ")":
                cuts.append(j+1)
        x, y, z = cuts
        assert run[:x] == run[x:y].strip() and z == len(run)
        h = f"(λu w.u u w {zero} (a (q r r q)) (w u w {zero}))"
        return f"(λa.q {h} {run[:x]} {run[y:].strip()})"

    d = parse("λr q s.s "+" ".join(share(side) for side in sides))
    assert normal(d)
    p = ap(i, d, d, i)
    gate = ap(step(ap(d, d)), i)
    assert normal(gate[0]) and step(step(p)) == gate
    return p, gate


def literal(x, w, copies):
    for a, side in zip(fields(plain(w)), sides, strict=True):
        ordinary = step(ap(parse("λx."+lab(ident, "x", side, copies)), x))
        op, args = spine(ordinary[0])
        assert op == i and len(args) == 6
        args[-1] = step(args[-1])
        assert a == (ap(*args),)
        stats["literal fields"] += 1
    places = list(find(plain(w), x))
    assert len(places) == 2
    return [at(w, path) for path in places]


def unfold_p(t):
    u = whsteps(t, 3)
    for j in ((0, 0, 1, 0), (0, 1, 0)):
        u = whsteps(u, 3, j)
    return u


def read_column(u):
    return tuple(top(w) for w in words(u))


def compare(copies):
    p, gate = build(copies)
    pp = number(p, count())
    u = unfold_p(pp)
    rec = literal(p, u, copies)
    # Use a proper right reduction I P -> P. Outside terms use index
    # ranges disjoint from nodes of P.
    x = number(ap(i, p), count())
    y = tagged(x, ())
    assert plain(y) == p
    right = read_column(y)
    assert len(right[0]) == 3 and all(len(w) == 1 for w in right[1:])
    assert len({j for row in right for j in row}) == sum(map(len, right))

    def weight(w):
        return sum(1 if j in right[0] else 3 for j in w)

    ww = unfold_p(y)
    target = literal(p, ww, copies)
    for side in range(2):
        delta = read_column(target[side])
        assert all(weight(a) <= weight(b) for a, b in zip(right, delta, strict=True))
        assert delta[0] != right[0]
        stats["weighted columns"] += len(right)
        # Damage the weights. The first column cannot meet domination.
        assert len(delta[0]) < len(right[0])
        stats["failed unit weights"] += 1

    # The actual projection starts with a different root on the
    # repeated input. Test the recurrence on P in both directions.
    for path in ((0,)*6, (1,)*6, (0, 1)*4):
        columns = list(map(read_column, rec))
        t = pp
        matrices = []
        for bit in path:
            v = whsteps(t, 3)
            assert plain(v) == step(gate)
            row = top(u[0])
            for side in reversed(matrices):
                row = tuple(j for s in row for j in columns[side][s])
            assert row == top(v[0]) and len(row) == 2
            matrices.append(bit)
            loc = (0, 0, 1) if bit == 0 else (0, 1)
            q, = find(plain(at(v, loc)), p)
            t = at(v, loc+q)
            stats["projection words"] += 1


def as_operator(f, copies):
    # The prefix on v eventually enters brackets during application.
    # All contractions can be charged, including the one with GI.
    _, gate = build(copies)
    h = parse("λr t.t (r r t)")
    v = ap(gate, ((f,),))
    x = ap(h, h, v)
    root = number(x, count())
    w = whsteps(root, 2+1+1+2+1)
    assert plain(w) == step(ap(f, x))
    for j in ((0, 0, 1, 0), (0, 1, 0)):
        w = whsteps(w, 1, j)
        w = whsteps(w, 1, j+(1,))
    children = literal(x, w, copies)
    d = list(map(read_column, children))
    for side in range(2):
        t, expected = root, top(w[0])
        for j in range(7):
            a = whsteps(t, 7)
            assert top(a[0]) == expected and len(expected) == len(top(w[0]))+int(j > 0)
            loc = (0, 0, 1) if side == 0 else (0, 1)
            q, = find(plain(at(a, loc)), x)
            t = at(a, loc+q)
            expected = tuple(z for k in expected for z in d[side][k])
            stats["flat projections"] += 1


def growing(f, copies):
    # Reducing the new identity body adds application and variable
    # letters at depth zero every time, even after reaching a literal I.
    r = step(ap(parse("λf r t.t (f (r r (λz.t z)))"), f))
    x = ap(r, r, i)
    root = number(x, count())

    def expose(t):
        v = whsteps(t, 4)
        for j in ((0, 0, 1, 0), (0, 1, 0)):
            v = whsteps(v, 1, j)
            v = whsteps(v, 1, j+(1,))
        shifted = ap(r, r, parse("λz.(λw.w) z"))
        positions = list(find(plain(v), shifted))
        assert len(positions) == 2
        for pos in positions:
            v = tagged(v, pos+(1, 0))
        return v, positions

    w, _ = expose(root)
    d = list(map(read_column, literal(x, w, copies)))
    for side in range(2):
        t, expected = root, top(w[0])
        for j in range(7):
            a, pos = expose(t)
            assert top(a[0]) == expected and len(expected) == len(top(w[0]))+2*j+int(j > 0)
            t = at(a, pos[side])
            expected = tuple(z for k in expected for z in d[side][k])
            stats["growing projections"] += 1


if __name__ == "__main__":
    for m in (1, 2):
        ff = probe(m)
        padded(m)
        compare(m)
        as_operator(ff, m)
        growing(ff, m)
    assert counts["standard and diagonal probes"] == 12
    print("PASS", stats, "and 12 probes")
