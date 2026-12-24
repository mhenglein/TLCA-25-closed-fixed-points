"""Stress the lift at every possible cut in the head of Ω w. Pure beta only."""
from beta import app, lam, parse, steps
from orbits import apply, contains, delta, omega, reduce_at
from payloads import seed


def masks(t, depth=0):
    # x has free index 0. Include an argument with a beta redex and free y.
    for hole in (depth, (depth, ((0,), depth + 1))):
        yield hole
    if lam(t):
        for u in masks(t[0], depth + 1):
            yield (u,)
    elif app(t):
        for u in masks(t[0], depth):
            for v in masks(t[1], depth):
                yield (u, v)
    else:
        yield t


def head(t):
    while app(t):
        t = t[0]
    return t


def expose(t):
    for k in range(5):
        if head(t) == 0:
            return k
        assert lam(head(t))
        path = ()
        u = t
        while app(u[0]):
            u = u[0]
            path += (0,)
        # Bind x and y before calling the independent named reducer.
        t = reduce_at(((t,),), (0, 0) + path)[0][0]
    raise AssertionError("head not reached")


def prune(t):
    if isinstance(t, int):
        return t
    if app(t) and t[0] == omega:
        return (omega, (0,))
    return tuple(map(prune, t))


def check():
    cases = set(masks(omega)) - {omega}
    cost = max(expose(apply(t, 1, delta)) for t in cases)
    print(len(cases), "nonempty Ω masks, max tested head steps", cost)
    # Replacing the second δ argument deep in Ω by x can open a new
    # head, so treating Ω as an atomic constant would miss this case.
    assert expose(((delta, ((0, 1),)), 1)) > 0
    # Negative control. A constant function can discard a mask.
    assert dict(steps((parse("λx.λy.y"), 0)))[()] == (0,)
    unseen = parse("λa b c d e f g h i j k.k")
    a, b = [seed(parse(s)) for s in ("λx.x", "λx y.x")]
    for t in (a, b):
        assert not contains(t, unseen)
        assert prune(t) == t
    for name in (a, b):
        for n in range(1, 9):
            t = name
            for _ in range(n):
                t = apply(omega, unseen, t)
            assert contains(t, unseen) and not contains(prune(t), unseen)
            u = prune(t)
            for _ in range(n):
                assert u[0] == (omega, (0,))
                u = u[1]
            assert u == name
    assert a != b
    print("16 finite displays, first operand removed and seed recovered")


if __name__ == "__main__":
    check()
