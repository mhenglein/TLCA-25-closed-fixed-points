"""Bounded controls for §§154–157. No list printer or semantic oracle.

Stages use the meeting-prefix f skeleton with sample prints and back
generators. Full de Bruijn contractions are compared with named replay.
"""
from collections import Counter

from cuts import I, O, app, lam
from frames import K
from recurrent import bot, compress, count, fire, full, follow, pack, pi
from replay import at, nodes, shift

tests = Counter()


def head(t, n, pos=()):
    for _ in range(n):
        p = pos
        while isinstance(at(t, p+(0,)), tuple) and len(at(t, p+(0,))) == 2:
            p += (0,)
        t = fire(t, p)
    return t


def succ(t):
    return (app(shift(t, 1), 0, I),)


def back(f, g, a, t):
    return app(g, f, g, a, t)


def front(p, q, t, mode):
    return (I, app(p, q, t), (O, t))[mode]


def stages():
    # p q a t w v, respectively 5 4 3 2 1 0. No closed print assumed.
    for mode in range(3):
        nested = app(5, 5, 4, 3, succ(2), 1, back(5, 4, 3, succ(2)))
        f = lam(6, app(5, 5, 4, 3, 2, (3, front(5, 4, 2, mode)), (nested, 0)))
        for g, a in [(K, 0), (O, I), (I, O)]:
            # One fresh free variable, 1, names the old payload.
            def stage(t, w, v):
                return app(f, f, g, a, t, w, v)

            t = ((0, I),)
            w = a, 1
            v = back(f, g, a, t)
            term = stage(t, w, v)
            pos = ()
            for j in range(1, 9):
                assert at(term, pos) == stage(t, w, v)
                next_t = succ(t)
                next_v = back(f, g, a, next_t)
                expected = stage(t, (a, front(f, g, t, mode)),
                                 (stage(next_t, w, next_v), v))
                term = head(term, 6, pos)
                assert at(term, pos) == expected
                pos += (1, 0)
                t, v = next_t, next_v
                assert at(term, pos+(0, 1)) == w
                # All earlier borders still have the same head and a tail.
                for i in range(j):
                    border = (1, 0)*i + (1,)
                    left, right = at(term, border)
                    assert at(left, (0,)*6) == f
                    assert head(left, 6)[0][0][0][0][0][0] == f
                    tests["borders"] += 1
                tests["openings"] += 1
    # Deep application nodes alone do not suffice. All can fire.
    u = 0
    for _ in range(9):
        u = I, u
    assert head(u, 9) == 0
    tests["released"] += 1


def chain(n, z):
    for _ in range(n):
        z = O, z
    return z


def below(a, t):
    if a == bot:
        return True
    if isinstance(a, int) or isinstance(t, int):
        return a == t
    return len(a) == len(t) and all(below(p, q) for p, q in zip(a, t))


def delay():
    d = ((O, (0, 0)),)
    x = d, d
    for n in range(1, 13):
        k = chain(n, bot)
        assert follow(k, full(k)) == k
        assert head(x, 1) == (O, x)
        assert below(k, chain(n, x))
        for i in range(14):
            z = chain(i, 0)
            assert below(k, z) == (i >= n)
            assert follow(z, full(z)) == z
            tests["chain"] += 1


def binder():
    e = lam(2, (0, app(1, 1, 0)))
    theta = e, e
    d = ((1, (0, 0)),)
    curry = ((d, d),)
    # The uncompressed body under the leading binder has free f at 0.
    assert fire(theta, ()) == ((0, (theta, 0)),)
    u, v = curry, fire(theta, ())
    for n in range(1, 9):
        u = fire(u, (0,)+(1,)*(n-1))
        v = fire(v, (0,)+(1,)*n+(0,))
        v = fire(v, (0,)+(1,)*n)
        prefix = bot
        for _ in range(n):
            prefix = 0, prefix
        assert below((prefix,), u) and below((prefix,), v)
        tests["prefix"] += 1
    c = fire((curry, I), ())
    c = fire(fire(c, (0, 0)), (1, 0))
    assert c == O and fire(c, ()) == c
    assert head((theta, I), 3) == (theta, I)
    tests["binder"] += 2


def partial_returns():
    k = pack(bot, I)
    l = len(list(nodes(k))) + 1
    j = lam(l+1, app(l, l, *(I,)*l))
    z = app(j, j, *(I,)*l)
    assert head(z, l+1) == z
    # F=R=P, L=I. The active input is not fixed.
    p = (pack(I, (0, pi(2, 1))),)
    x = pack(z, I)
    for t in (x, k, pack(I, I)):
        result = head(head((p, t), 1), 3, (0, 1))
        assert result == pack(I, I) and below(k, result)
        tests["strict"] += 1
    # Two families with a disappearing hole, including the constant version.
    d = ((O, (0, 0)),)
    w = d, d
    for use_second in (True, False):
        for param in (bot, O):
            second = (0, pi(2, 1)) if use_second else I
            f = (pack((param, w), second),)
            u = head((f, k), 1)
            if use_second:
                u = head(u, 3, (0, 1))
            assert compress(u) == (k if param == bot else pack((O, w), I))
            tests["clearance"] += 1
    # Dropping purity. At I arbitrary iterates retain a free input.
    u = 0
    f = lam(2, (I, 1))
    for n in range(1, 7):
        u = fire(fire((f, u), ()), (0,))
        assert u == lam(n, n)
        tests["no_clearance"] += 1


if __name__ == "__main__":
    stages()
    delay()
    binder()
    partial_returns()
    print(dict(sorted(tests.items())), count["named"])
