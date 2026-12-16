"""Tests for the reset and intersection calculations in §§74–75.

One small printer, no self-referential certificate enumeration. Compare
finite paths and normal readings only. An equality of the tested updates
is not a criterion for arbitrary operators.
"""
from check import ap, counts, i, k, k2, lam, pair, parse, probes, shift, spine, step, sub
from power_paths import fixture
from shared_gate import enter
from whole_inputs import argument, inspect, om, program, six, tag_input


def projection(n, j):
    t = n - 1 - j
    for _ in range(n):
        t = (t,)
    return t


def read_map(ix):
    """Build a closed operator reading a tuple. -1 means a constant."""
    pieces = (ap(1, projection(len(ix), j)) if j >= 0 else i for j in ix)
    return ((ap(0, *pieces),),)


def action(r):
    return ((ap(0, tag_input(r, 1, 0), ap(1, k2)),),)


def norm(t):
    # Only used on the small updates. Hold Ω as a literal. Its only
    # contraction gives itself. The result is the reduct being inspected.
    if isinstance(t, int) or t == om:
        return t
    if lam(t):
        return (norm(t[0]),)
    a = norm(t[0])
    if lam(a):
        return norm(sub(a[0], t[1]))
    return (a, norm(t[1]))


def uses(t, depth=0):
    if isinstance(t, int):
        return t == depth
    return any(uses(v, depth + lam(t)) for v in t)


def compare_six(g):
    # Cross-check the optimized substitution in whole_inputs.py
    # against the general de Bruijn operation on small closed programs.
    six(g)
    for name, x in probes(None, g):
        path = [x]
        for _ in range(9):
            head, args = spine(x)
            if head == g and len(args) == 1 and args[0] in path:
                break
            x = step(x)
            path.append(x)
        else:
            raise AssertionError(name)
        counts["independent probe checks"] += 1


def invariant_program(f, selector):
    # Within the outer x,s binders install V_x = λr t.N(x,T(r r t)).
    tag, _ = program(f)
    labels = spine(f[0][0])[1]
    root, args = spine(enter(labels[0][0], 6))
    old = (ap(root, *args),)
    # Shift x by two further binders r,t. Replace the new front.
    root, args = spine(shift(old, 2)[0])
    args[3] = (0, shift(tag(ap(1, 1, 0)), 1))
    v = (((ap(root, *args),),),)
    raw = ap(v, v, ap(selector, ap(0, i, i, k2)))
    g = ((ap(0, raw, labels[1]),),)
    six(g)
    return g


def skip(phi, value):
    # δ δ value ->* δ δ (phi value). Use a closed phi.
    half = ((ap(1, 1, ap(phi, 0)),),)
    return ap(half, half, value)


def feedback(f, tag):
    # Include a selector which forgets its input.
    for j, selector in enumerate((i, read_map([0, -1, 2]), (i,), k)):
        g = invariant_program(f, selector)
        reader = enter(ap(g, 1, argument(0), k), 7)
        x = 1
        inspect(enter(reader, 2), x, tag(reader))
        assert norm(spine(reader)[1][-1]) == norm(ap(selector, 0))
        assert uses(norm(spine(reader)[1][-1])) == (j != 2)
        counts["recursive fronts"] += 1
    for op in (i, k, (i,), read_map([0, -1, 2])):
        t, raw = 0, skip(op, 0)
        for _ in range(4):
            raw = step(raw)
            assert spine(raw)[1][-1] == t
            t = ap(op, t)
            raw = step(raw)
            assert raw == skip(op, t)
            assert uses(norm(t)) == (op != (i,))
            counts["pending and advanced"] += 1
    # The two updates copy opposite coordinates twice. Neither
    # word can erase all inputs but simultaneous invariance does.
    for j in range(2):
        duplicator = read_map([j, j])
        z = pair(0, 1)
        assert norm(ap(duplicator, z)) == pair(j, j)
        counts["split inputs"] += 1


def verify():
    f, _ = fixture()
    tag, build = program(f)
    masks = [read_map([j if m & (1 << j) else -1 for j in range(3)]) for m in range(8)]
    shifts = [read_map([*range(1, n), -1]) for n in range(1, 6)]
    # M ignores its argument, or never consumes it.
    machine = [parse("λz s.s ((λv.λj.j) (z (λx y.y))) (λx.x)"),
               parse("λz s.s (((λx.x x) (λx.x x)) (z (λx y.y))) (λx.x)")]
    updates = masks + shifts + machine + [i, (i,), (ap(om, 0),)]
    for r in updates:
        g = build(r)
        compare_six(action(r))
        if r in (masks[3], shifts[2], i):
            # X is the free variable 1. Read at C_t, then K0.
            t = 0
            left = enter(ap(g, 1, argument(t), k), 7)
            inspect(left, 1, tag(tag_input(r, 1, argument(t))))
            assert norm(ap(argument(t), i, i, k2)) == t
            assert norm(tag_input(r, 1, argument(t))) == norm(ap(1, argument(ap(r, t)), k))
            counts["front transitions"] += 1
    for r, delay in zip(shifts + machine, [1, 2, 3, 4, 5, 1, 2], strict=True):
        z = s = 0
        for j in range(1, delay + 2):
            z = norm(ap(r, z))
            s = norm(argument(ap(r, ap(s, i, i, k2))))
            assert uses(z) == uses(s) == (j < delay)
            assert norm(sub(s, argument(0))) == norm(argument(z))
            counts["delay tests"] += 1
    for a, r in enumerate(masks):
        for b, s in enumerate(masks):
            meet = masks[a & b]
            assert norm(ap(r, ap(s, 0))) == norm(ap(meet, 0))
            assert (norm(ap(r, ap(s, 0))) == norm(ap(r, 0))) == (a & b == a)
            assert norm(ap(action(r), ap(action(s), 0))) == norm(ap(action(meet), 0))
            counts["ordered mask pairs"] += 1
    # Noncommuting idempotents need not have an absorbing product.
    x, y = read_map([0, 0]), read_map([1, 1])
    for r in (x, y):
        build(r)
        compare_six(action(r))
        assert norm(ap(r, ap(r, 0))) == norm(ap(r, 0))
    assert norm(ap(x, ap(y, 0))) != norm(ap(y, ap(x, 0)))
    assert norm(ap(x, ap(y, 0))) == norm(ap(y, 0))
    assert norm(ap(y, ap(x, 0))) == norm(ap(x, 0))
    counts["noncommuting controls"] += 1
    feedback(f, tag)


if __name__ == "__main__":
    verify()
    print(dict(counts))
