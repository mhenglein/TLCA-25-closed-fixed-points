"""Finite sanity checks on the simultaneous unfold/develop identities."""
from functools import cache
from audit import count, plug, step


@cache
def terms(n, depth):
    if n == 1:
        return tuple(range(depth))
    return (tuple((t,) for t in terms(n-1, depth+1)) +
            tuple((f, a) for i in range(1, n-1) for f in terms(i, depth)
                  for a in terms(n-1-i, depth)))


def develop(t):
    r = step(t, True)
    return t if r is None else r


def trial(f, p):
    marker = ((1, 1), 0)
    u, a = 0, (f, 0)
    e = (((f, marker),),)
    for _ in range(2):
        assert e == ((plug(a, marker),),)
        x = ((e, e), p)
        m = plug(u, x)
        a, e = develop(a), develop(e)
        y = ((e, e), p)
        half = develop(x)
        assert half[0] == (plug(a, ((e, e), 0)),) and half[1] == p
        assert plug(half[0][0], p) == plug(a, y)
        body = develop(u)
        assert develop(m) == plug(body, half)
        u = plug(body, a)
        assert plug(body, plug(a, y)) == plug(u, y)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    delta = ((0, 0),)
    tag = ((delta, delta), ((0,),))
    nterms = 0
    for size in range(2, 9):
        operators = terms(size, 0)
        assert len(operators) == count(size, 0)
        for f in operators:
            for p in (0, tag):
                trial(f, p)
            nterms += 1
    print(nterms, 'closed operators, two parameters, two rounds each')
