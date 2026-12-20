"""Finite checks of the crossing argument. No lambda calculus oracle."""
from itertools import product

b, h, a = 0, 1, 2


def run(length, weights, gap):
    # b < h < a, and incomparable transient states indexed by time to b.
    states = tuple(range(length + 3))
    side = (b, h, a)

    def power(x, d):
        if x in side:
            return x
        return x - d if x - a > d else b

    def letter(x, d, p, extra):
        # p=b recovers the power at the baseline extra=b.
        z = power(x, d)
        return max(p, extra, z) if z in side else z

    def le(x, y):
        return x == y or (x in side and y in side and x <= y)

    for d in weights:
        for x in states:
            assert letter(x, d, b, b) == power(x, d)
        assert letter(b, d, a, b) == a
        for x, p, extra in product(states, side, side):
            args = [x, p, extra]
            for j in range(3):
                if args[j] in (b, h):
                    up = args.copy()
                    up[j] += 1
                    assert le(letter(x, d, p, extra), letter(up[0], d, *up[1:]))

    # Calculate the bound from the synchronized test alone.
    width = (gap + 1) * max(weights)
    n = next(i for i in range(length + 1)
             if all(letter(power(x, i + r), d, a, b) == a
                    for x, r, d in product(states, range(width), weights)))
    bound = n + gap + 1
    # Independently propagate the full reachable sets with trailing gap counter.
    frontier = {(x, 0) for x in states}
    overshoot = False
    for step in range(bound):
        successors = set()
        for (x, zeros), d, extra in product(frontier, weights, side):
            successors.add((letter(x, d, a, extra), 0))
            if zeros < gap:
                successors.add((letter(x, d, b, extra), zeros + 1))
            if step < n < step + d and 1 in weights:
                overshoot = True
        frontier = successors
    assert {x for x, _ in frontier} == {a}
    assert letter(b, weights[0], b, b) == b != a  # no designated letter
    return overshoot, bound


def control():
    from pathlib import Path
    from runpy import run_path
    tools = run_path(str(Path(__file__).resolve().parents[1] / "fixed-descent" / "control.py"))
    lam, app, steps, named = (tools[s] for s in ("lam", "app", "steps", "named_step"))
    contractions = 0

    def nf(t):
        nonlocal contractions
        for _ in range(60):
            hit = next(steps(t), None)
            if hit is None:
                return t
            path, u = hit
            assert named(t, path) == u
            contractions += 1
            t = u
        raise AssertionError("unresolved control")

    i, k, k2 = (0,), lam(2, 1), lam(2, 0)
    p, q, r = (lam(3, j) for j in (2, 1, 0))

    def triple(x, y, flag):  # closed fields
        return lam(1, app(0, x, y, flag))

    a0, b0 = triple(i, i, k2), triple(i, i, k)
    x, y = triple(k, i, k2), triple(i, k, k2)
    t = lam(2, app(0, i, app(1, p), k2))
    u = lam(2, app(0, app(1, q), i, k2))
    assert len({nf(z) for z in (a0, b0, x, y)}) == 4
    for v in (t, u):
        m = lam(2, app(1, r, 0, app(v, 0)))
        assert nf(lam(1, app(m, b0, 0))) == i
        assert nf(lam(1, app(m, a0, 0))) == nf(v)
        assert nf(app(m, a0, b0)) == a0
        assert nf(lam(1, app(v, app(v, 0)))) == lam(1, a0)
    assert nf(app(t, x)) == y and nf(app(u, y)) == x
    print("cross-checked beta contractions", contractions)


if __name__ == "__main__":
    tests = [run(m, ds, q) for m, ds, q in product(
        range(13), ((1,), (2,), (1, 3), (2, 5), (1, 2, 4)), range(4))]
    assert any(overshoot for overshoot, _ in tests)
    print("systems", len(tests), "allowing overshoot", sum(s for s, _ in tests),
          "maximum bound", max(n for _, n in tests))
    control()
