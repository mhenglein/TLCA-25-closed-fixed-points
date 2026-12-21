"""Finite controls for route-c-stream-cuts.md. Both reducers, closed terms."""
from itertools import product

import beta
import reference
from adjacent import development
from common_cuts import bind
from feedback_rows import apply, contract

I = beta.parse("λx.x")
FIRST = beta.parse("λx y.x")
SECOND = beta.parse("λx y.y")
D = beta.parse("λr t p.p t (r r t)")
OMEGA = beta.parse("(λx.x x)(λx.x x)")


def pair(a, b):
    # Both terms are closed.
    return (apply(0, a, b),)


def stream(cells):
    tail = apply(D, D, cells[-1])
    for cell in reversed(cells[:-1]):
        tail = pair(cell, tail)
    return tail


def check_stream(engine):
    assert list(engine(OMEGA)) == [((), OMEGA)]
    count = 0
    for n in range(1, 6):
        for cells in product((FIRST, SECOND), repeat=n):
            s = stream(cells)
            # Advance the last cell only. The prefix contains n-1 pair binders.
            path = (0, 1)*(n-1)
            t = contract(engine, s, path+(0,))
            assert development(s) == t
            assert contract(engine, t, path) == stream(cells+(cells[-1],))
            # After syntactic Omega cancellation, probe up to two cells past it.
            for j in range(n+2):
                t = apply(s, *([SECOND]*j), FIRST)
                for _ in range(6*(n+2)):
                    if t == cells[min(j, n-1)]:
                        break
                    t = next(engine(t))[1]
                else:
                    raise AssertionError((n, j))
                count += 1
    return count


def check_restart(engine):
    for r in range(1, 5):
        # A normal tuple decoder for the activation check only.
        w = bind(apply(0, *range(r, 0, -1)), r+1)
        e = bind(apply(0, *range(r, 0, -1)), r+1)

        def half(tags):
            return bind(apply(0, *(apply((2, 2), t, w, e) for t in tags)), 3)

        def seed(a, b, c):
            return apply(half(a), half(b), c, w, e)

        a = tuple((I, bind(0, j+1)) for j in range(r))
        b = tuple((I, bind(j, j+2)) for j in range(r))
        c = (I, OMEGA)
        raw = seed(a, b, c)
        t = raw
        for depth in (3, 2, 1):
            t = contract(engine, t, (0,)*depth)
        assert t == apply(w, *(seed(b, b, x) for x in a), e)
        # Develop all the tags before firing the pair.
        a1, b1 = [tuple(map(development, v)) for v in (a, b)]
        t = contract(engine, seed(a1, b1, development(c)), (0,)*3)
        assert t == development(raw)
        for depth in (2, 1):
            t = contract(engine, t, (0,)*depth)
        assert t == apply(w, *(seed(b1, b1, x) for x in a1), e)


def check_mixed(engine):
    # Two distinct old slots, using identity labels in place of forests.
    for n in range(5):
        def half(x, y):
            a, b = [apply((n, n), *([tag]*n)) for tag in (x, y)]
            body = (OMEGA, (apply(0, beta.lift(a, 1),
                                     apply(D, D, beta.lift(b, 1))),))
            return bind(body, n+1)

        h = half(FIRST, SECOND)
        k = half(I, OMEGA)
        t = apply(h, k, *([I]*n))
        for d in reversed(range(n+1)):
            t = contract(engine, t, (0,)*d)
        assert t == (OMEGA, stream([apply(k, k, *([tag]*n))
                                    for tag in (FIRST, SECOND)]))


if __name__ == "__main__":
    for reducer in beta.steps, reference.steps:
        probes = check_stream(reducer)
        check_restart(reducer)
        check_mixed(reducer)
        print(reducer.__module__, probes, "probes, restarts 1..4, mixed halves 0..4")
