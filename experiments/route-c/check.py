"""Deterministic cross-checks and attempts to break the Route C arguments."""
from functools import lru_cache
from beta import compare, cone, head, parse, steps
from probe import I, OMEGA, Y, diagonal, example, generators
import reference


@lru_cache(None)
def terms(nodes, depth):
    if nodes == 1:
        return tuple(range(depth))
    out = [(b,) for b in terms(nodes-1, depth+1)]
    for left in range(1, nodes-1):
        out.extend((a, b) for a in terms(left, depth)
                   for b in terms(nodes-1-left, depth))
    return tuple(out)


def replay(t, path):
    for pos in path:
        t = dict(reference.steps(t))[pos]
    return t


def check_steps():
    count = edges = 0
    for nodes in range(1, 10):
        for t in terms(nodes, 0):
            actual = list(steps(t))
            assert actual == list(reference.steps(t)), t
            count += 1
            edges += len(actual)
    assert parse("λx x.x") == ((0,),)
    assert replay(parse(r"\x.(\y z.y z) x"), [(0,)]) == parse("λx z.x z")
    print("closed terms through 9 nodes", count, "contractions", edges)


def check_basics():
    o, oo = OMEGA, (OMEGA, OMEGA)
    for t in (o, oo):
        assert {v for _, v in reference.steps(t)} == {t}
        assert head(t, 1, 256) == "⊥"
        assert compare((I, t), t)[0] == "JOIN"
    assert compare(o, oo) == ("DISJOINT", (1, 1))
    assert compare(I, parse("λx y.x y")) == ("HEAD_CONFLICT", ())
    assert compare((o,), (I,)) == ("HEAD_CONFLICT", ())
    assert compare(((0, o),), ((0, I),)) == ("HEAD_CONFLICT", (0,))
    assert compare((I, I), I, limit=1)[0] == "UNKNOWN"
    assert compare((I, I), I, nodes=3)[0] == "UNKNOWN"
    # A large explicit cap can exceed Python's stack before the search cutoff.
    assert compare(I, diagonal(I, 720), limit=1, nodes=5000, depth=0)[0] == "UNKNOWN"
    assert head((I, I), 0, 256) is None
    assert head((I, I), 1, 256) == (1, 0, ())
    # A repeated head with a growing stack. Explicit independent replay.
    r = parse("λx.x x (λy.y)")
    assert replay((r, r), [()]) == ((r, r), I)
    assert head((r, r), 1, 256) == "⊥"
    # Bound names reset on crossing a lambda. Head arguments are not reduced.
    assert head(parse("λx.x ((λz.z) x)"), 0, 256) == (1, 0, ((I, 0),))
    print("finite cones, observations, beta-only and cutoffs passed")


def check_candidates():
    f, (a, b) = example()
    for t in (a, b):
        assert replay((f, t), [(), (0,0,0), (0,0), (0,0,0), (0,0), (0,), ()]) == t
        assert compare(t, (Y, f)) == ("HEAD_CONFLICT", ())
    assert compare(a, b) == ("HEAD_CONFLICT", ())
    total = 0
    for op in (f, I, OMEGA, (OMEGA,), parse("λx.x x"), parse("λx y.y (x y)")):
        for label, p in generators(op, 3):
            status, proof = compare((op, p), p, limit=96)
            assert status == "JOIN", (op, label, status)
            assert replay((op, p), proof[0]) == replay(p, proof[1])
            total += 1
    print("two-state cover refuted, generator joins replayed", total)


def left_index(t):
    while isinstance(t, tuple):
        t = t[0]
    return t


def check_spine():
    count = 0
    for m, s in [(0, "λx.x"), (0, "λx.x x"), (1, "λx y.x (x y)"),
                 (2, "λx y z.x (y z) x ((λt.z) (x x))")]:
        f = parse(s)
        for n in range(4):
            w = diagonal(f, n)
            c = cone(w, limit=80)
            for r in c.parents:
                assert left_index(r) == m + n, (s, n, r)
                assert list(steps(r)) == list(reference.steps(r)), (s, n, r)
                count += 1
    # Attempt to drop the head premise. All P_n reach the same raw
    # left index, even though x survives visibly in F to every power.
    branch = parse("λx y.y x")
    for n in range(4):
        w = diagonal(branch, n)
        assert left_index(w) == 0
    # Erasure is possible after the first unfolding.
    erase = parse("λx y.y (x (λp.λq.q))")
    target = parse("λy.y (λq.q)")
    for n in range(3):
        p = diagonal(erase, n)
        status, proof = compare(p, target, limit=192)
        assert status == "JOIN", (status, n)
        assert replay(p, proof[0]) == replay(target, proof[1])
    print("head-variable reducts checked", count, "branch and erasure controls passed")


if __name__ == "__main__":
    check_steps()
    check_basics()
    check_candidates()
    check_spine()
