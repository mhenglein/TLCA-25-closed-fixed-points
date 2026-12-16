"""Bounded beta witnesses for §§32–34. Run with python3 -B.

Both list ends print the same actual fixed pair. The printer does not
include the extra enumerations of §29. No comparison decides inequivalence.
"""
from check import (ap, counts, fields, fst, head_path, i, ident, k, normal,
                   omega, pair, parse, probes, snd, spine, step)
from shared_gate import enter
from single_gate import guard, label


def fixture():
    def row(q, x, side):
        source = label(q, x, side)
        data = f"({guard('t')} {ident} {fst})"
        assert source.count(data) == 6
        return source.replace(data, f"({guard('t')} {ident} r r {ident})")

    p = "(q r r q)"
    half = parse(f"λr q h.h {row('q', p, fst)} {row('q', p, snd)}")
    assert normal(half)
    s = ap(i, half, half, i)
    f = step(ap(parse(f"λr x h.h {row(ident, 'x', fst)} {row(ident, 'x', snd)}"), half))
    for name, point in probes(None, f):
        out = fields(point)
        assert any(fields(ap(f, t)) == out for t in head_path(point, 24)), name
        counts["standard and diagonal probes"] += 1
    assert enter(s, 3) == step(ap(f, s))
    return f, s


def free_variable():
    # De Bruijn indices f = 0, x = 1
    a = parse(f"λf r x s.s {ident} (r r (f x))")[0]
    b = parse(f"λf r t.f (r r (λs.s {ident} t))")[0]
    x = 1
    for depth in range(5):
        c, successor = ap(a, a, x), ap(a, a, (0, x))
        assert enter(c, 2) == pair(i, successor)
        assert enter(ap(b, b, successor), 2) == (0, ap(b, b, enter(c, 2)))
        # The direct projection followed by powers satisfies the same law.
        assert x == apply_many(0, depth, 1)
        assert (0, x) == apply_many(0, depth, (0, 1))
        x = (0, x)
        counts["shifts"] += 1
    assert normal(i) and normal((0, i)) and i != (0, i)


def apply_many(f, n, v):
    for _ in range(n):
        v = (f, v)
    return v


def paths(f, s):
    d, e = pair(parse(omega), parse(omega)), pair(i, k)

    def finish_print(h):
        op, args = spine(h)
        assert op == args[0] and len(args) == 5 and args[3][0] == 0
        value = enter(args[3][1], 5)
        assert value == s
        args[3] = (0, value)
        return ap(op, *args)

    for side in range(2):
        def ordinary(v):
            return step(fields(ap(f, v))[side][0])

        def joined(x, y):
            # H0(x, B1(y) G0) with the identity on G0 still present.
            op, args = spine(ordinary(x))
            next_row = enter(ordinary(y), 5)
            child, old = next_row[1]
            assert old == args[-1]
            assert spine(child)[1][3] == (0, y)
            return ap(op, *args[:-1], (child, old))

        for p, q in ((1, 1), (1, 2), (2, 3)):
            depth = q - p
            for v in (d, e):
                # Axis at x = S. The surrounding p-1 levels are unchanged.
                z = apply_many(f, depth, v)
                assert finish_print(enter(ordinary(z), 5)) == joined(s, z)
                assert apply_many(f, p, z) == apply_many(f, q, v)
                # Axis at y = S. Collapse the inner F^depth S by the
                # equation checked in fixture() and expand the empty tail.
                base = ordinary(v)
                child, old = enter(base[1], 4)
                front, (new, empty) = joined(v, s)
                assert (base[0], (finish_print(child), old)) == (front, (new, step(empty)))
                counts["field joins"] += 2
            # The two positions at a mixed input are genuinely different
            # sites, also when both inputs are D.
            for v in (d, e):
                z = apply_many(f, depth, v)
                top = joined(d, z)
                first = spine(top)[1][3]
                second = spine(top[1][0])[1][3]
                assert (first, second) == ((0, d), (0, z))
                assert d != s and z != s
                counts["slot checks"] += 1
        assert ordinary(d) != ordinary(e)  # literal stops for the constant control


if __name__ == "__main__":
    paths(*fixture())
    free_variable()
    print(dict(counts))
