"""Controls for route-c-feedback-rows.md. Python 3, no dependencies."""
from itertools import product

import beta
import reference


def finite_tables():
    # A,B,C = 0,1,2. Check operations on AA, AB, BA, with all constants.
    total = 0
    failed = []
    for a, b, c, d, e, f in product([0, 1], [0, 2], [0, 1], range(3), range(3), [0, 1]):
        q = (0, 1, a, 0, b, c, d, e, f)
        total += 1
        vectors = {(0, 0, 1), (0, 1, 0), *((i, i, i) for i in range(3))}
        while True:
            new = {tuple(q[3*i+j] for i, j in zip(x, y))
                   for x in vectors for y in vectors} - vectors
            if not new:
                break
            vectors.update(new)
        if (0, 1, 1) not in vectors:
            failed.append("".join("ABC"[i] for i in q))
    assert total == 144 and failed == ["ABBACBABB", "ABBACBACB"]
    print(total, "tables, no unit at A:", failed)


def apply(op, *args):
    for arg in args:
        op = op, arg
    return op


def contract(engine, t, path=()):
    return next(u for p, u in engine(t) if p == path)


def opening(engine, op, tag):
    # Guard all applications below a new outer j. The source is closed.
    def guard(t, depth):
        if isinstance(t, int):
            return t
        if beta.lam(t):
            return (guard(t[0], depth+1),)
        return apply(depth, *(guard(child, depth) for child in t))

    code = (guard(op, 0),)
    j = beta.parse("λa b.a b")
    w = beta.parse("λs z k.k (λa b.a b) s z")
    call = apply((2, 2), tag, w, code)
    half = (((apply(0, call, call),),),)
    seed = half, half
    s = apply(seed, tag, w, code)
    assert not list(engine(half))
    assert [p for p, _ in engine(seed)] == [()]
    assert contract(engine, seed) == ((apply(0, s, s),),)

    # Decode just the program, leaving both inputs intact.
    def expose(t, left, right):
        for depth in (2, 1, 2, 1, 0):
            t = contract(engine, t, (0,)*depth)
        assert t == apply(code, j, left, right)
        code_j = t[0][0]
        # Eliminate a guard, then its two arguments, before visiting children.
        decoded = contract(engine, code_j)
        def unguard(orig, path=()):
            nonlocal decoded
            if isinstance(orig, int):
                return
            if beta.lam(orig):
                unguard(orig[0], path + (0,))
                return
            decoded = contract(engine, decoded, path + (0,))
            decoded = contract(engine, decoded, path)
            for i, child in enumerate(orig):
                unguard(child, path + (i,))
        unguard(op)
        assert decoded == op

    expose(contract(engine, s, (0, 0, 0)), s, s)
    # A fresh variable z under one outer binder replaces only the active copy.
    # Keep that binder even for the named implementation's closure check.
    reading = ((apply(0, s, 2),),)
    t = (apply(reading, tag, w, code),)
    for depth in (2, 1, 2, 1, 0):
        t = contract(engine, t, (0,) + (0,)*depth)
    assert t == (apply(code, j, s, 0),)
    return seed


if __name__ == "__main__":
    finite_tables()
    for steps in beta.steps, reference.steps:
        seeds = [opening(steps, beta.parse(op), beta.parse(tag))
                 for op in ("λx y.x y", "λx y.(λu.x) (y y)", "λx y.λu.u y (x x)")
                 for tag in ("λi.i", "λa b.b", "λa b.a")]
        assert len(set(seeds)) == 9
    print("9 disjoint seed shapes, both evaluators passed")
