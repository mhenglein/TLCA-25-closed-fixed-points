"""Small direct tests of §16. Python 3.12, zero-based de Bruijn terms.

Closed inputs include divergent terms. A path is a list of redex positions.
The short reduction cap checks displayed identities only.
"""
from collections import Counter
from itertools import product

import cuts
from cuts import D, I, O, app, classify, lam, path, redexes, terms

K = lam(2, 1)
J = lam(2, app(1, 0))
R = lam(2, app(0, J, 1))
FLIP = lam(3, app(2, 0, 1))
B = lam(4, app(0, 3, app(1, 2)))
E_STEPS = [(), (0,), (0, 0), (0,), ()]
stats = Counter()


def encode(t):
    # t is closed
    return lam(1, app(0, B, t))


def proof(t, ps):
    return path(t, ps)[0]


def check(g, x, left, right, expected):
    value, _ = classify(g, x, left, right)
    stats["label_"+str(value)] += 1
    assert value == expected


def tagged(i, q):
    v = lam(3, app(0, app(2, 2, i, R, q)))
    s = app(v, v, i, R, q)
    assert proof(s, [(0, 0, 0), (0, 0), (0,), (0,), ()]) == app(q, J, s)
    stats["tag"] += 1


def lift(g, x, left, right, expected):
    check(g, x, left, right, expected)
    # The recursive part of the encoding, B, stays literal.
    slot = (0, 1)
    check(encode(g), encode(x), [slot+p for p in left],
          E_STEPS+[slot+p for p in right], 2)
    stats["pairs"] += 1


def normal(t):
    for _ in range(25):
        r = next(redexes(t), None)
        if r is None:
            return t
        t = proof(t, [r])
    raise AssertionError("UNKNOWN: exceeded the normalization test cap")


def controls():
    null = app(cuts.E, cuts.E)
    # One strict source, a binder fixed point and a periodic zero.
    lift(D, I, [], [(), ()], 1)
    lift(D, null, [()], [()], 0)
    assert proof(null, [()]) == app(null, null)
    # A single all-binder recoding allows both zero and two at identity.
    for t in [I, K, O, null]:
        lift(I, t, [], [()], 0)
        check(I, encode(t), [], [()], 0)
    for k in range(1, 7):
        args = [I]*k
        p = lam(1, app(0, *args))
        h = lam(1, app(0, 0, *args))
        w = app(h, h)
        lift(p, w, [()], [()], 0)
        lift(p, I, [], [()]+[(0,)*j for j in reversed(range(k))], k)
        # Forgetting the zero condition would count the binder too.
        assert proof(w, [()]) == app(w, *args)
        assert proof(app(w, *args), [(0,)*k]) == app(w, *args, *args)
        stats["two_lengths"] += 1
    # Three-corner test at a periodic zero. The last two input pairs
    # use a constant at an aperiodic zero in the abstract test.
    w = app(lam(1, app(0, 0, I)), lam(1, app(0, 0, I)))
    for a, b, left, right in [
        (I, I, [()], []), (I, w, [()], []), (w, I, [], [()])
    ]:
        assert proof(app(a, b), left) == proof(b if a == I else a, right)
        stats["periodic_corners"] += 1
    for t in (O, app(O, I), app(O, D, K)):
        for f, rows in ((K, [(I, I, I), (t, I, t)]),
                        (lam(2, 0), [(I, I, I), (I, t, t)]),
                        (lam(2, t), [(t, I, t), (I, t, t)])):
            for a, b, target in rows:
                assert proof(app(f, a, b), [(0,), ()]) == target
            stats["two_corners"] += 1
    # Two initial binders are essential to this particular swap.
    for z in [K, lam(2, 0), J, FLIP, lam(2, app(0, 1)), I, lam(1, app(0, K))]:
        t = z
        for i in range(1, 5):
            t = app(FLIP, t)
            if i == 2:
                two = normal(t)
            if i == 4:
                assert normal(t) == two
                stats["idempotence"] += 1
    assert normal(app(FLIP, K)) == lam(2, 0)
    assert normal(app(FLIP, FLIP)) != FLIP
    assert normal(app(FLIP, app(FLIP, I))) != I


def small_maps():
    # Direct two-point check at concrete terms. No enumeration of beta classes.
    tests = (I, K, lam(2, 0), O, app(O, D), app(I, O), app(cuts.E, cuts.E))
    for i, q in product((I, J, K), tests):
        tagged(i, q)
    for t, u in product(tests, repeat=2):
        assert proof(app(encode(t), encode(u)), E_STEPS) == encode(app(t, u))
        stats["application"] += 1
    # A fixed function applied to an aperiodic zero has a literal extension
    # whenever its open head is the input. Check on all short normal bodies.
    for size in range(1, 9):
        for body in terms(size, 1):
            if next(redexes(body), None) is not None:
                continue
            if isinstance(body, tuple) and len(body) == 1:
                continue
            g = lam(1, body)
            for w in (O, app(O, I), app(O, D, K), app(O, app(I, O))):
                z = proof(app(g, w), [()])
                length = 0
                while z != w:
                    assert len(z) == 2
                    z = z[0]
                    length += 1
                # Compare to an unshared machine reading with a rigid name.
                event = list(cuts.visits(app(g, -1), 30))[-1]
                assert event.kind == "head" and event.height == length
                stats["extensions"] += 1


if __name__ == "__main__":
    controls()
    small_maps()
    stats["steps_also_named"] = cuts.stats["steps"]
    print(dict(sorted(stats.items())))
