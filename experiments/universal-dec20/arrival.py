"""Checks for §§222–223 and the stream control of §227.

Use a trivial list operation and free fields. These tests check header,
entry, and stream mechanics only. Exhausted fuel is UNKNOWN.
"""
from collections import Counter
from itertools import product

from argument_row import ALL, cells
from cuts import D, I, O, app, lam, redexes
from fibres import iterate
from inert_row import pending, tests as stops
from omega_row import K, LIT, R
from recurrent import pack, pi
from selector_tables import letter, state
from self_row import A, code, ski
from state_calls import Calls, leaf
from stored import KAP, delayed, store

tests = Counter()
JC = lam(2, (1, 0))


def guard(t, depth=0):
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return (guard(t[0], depth+1),)
    return app(depth, guard(t[0], depth), guard(t[1], depth))


def inspect(t):
    m = Calls()
    h, args = m.wh(leaf(t), (leaf(-7),))
    assert h == -7 and len(args) == 5
    assert m.reify(args[0]) == A and m.reify(args[4]) == K
    word, v = pending(m, args[2], 2)
    assert m.reify(v) == -7
    return m, args, word


def reader():
    # Q J' always reads the normal header with field Ω x.
    q = (guard((state(I, K, (O, 0)),)),)
    a = lam(6, app(4, JC, 3))
    assert not list(redexes(q)) and not list(redexes(a))
    for x in (I, K, R, D, O, (O, O), -1):
        t = (app(0, a, q, x),)
        m, args, field = inspect(iterate(t, 1, LIT))
        assert m.reify(args[1]) == I and m.reify(args[3]) == -7
        out = leaf((t, pi(3, 2)))
        for c in (out, field):
            if x == O:
                pending(m, c, 0)
            elif x == (O, O):
                inside, = pending(m, c, 1)
                pending(m, inside, 0)
            else:
                assert m.reify(c) == x
            tests["read"] += 1


def first():
    b = letter(0, (ALL, pack(1, (2, KAP))))
    h = lam(8, state(4, 1, (O, cells((2, KAP), b))))
    p = code((ski(h), "I"))
    rho = Calls().wh(leaf((store(p, I, -2, (R,)), pi(5, 3))))[1]
    assert len(rho) == 3
    # Use the literal fourth field of the storage header.
    rho = store(p, I, -2, (R,))[0][0][1]
    for depth, x in product(range(5), (K, R)):
        s = (app(0, A, p, app(O, -1, 0), app(x, 0, rho), K),)
        t = delayed(depth, s)
        m, args, w = inspect(iterate(t, depth, LIT))
        assert m.reify(w) == -1
        if x == K:
            assert m.reify(args[3]) == -7
        else:
            assert m.wh(args[3])[0] == "binder"
        m, args, w = inspect(iterate(t, depth+1, LIT))
        middle, _ = pending(m, w, 2)
        original, _ = pending(m, middle, 2)
        assert m.reify(original) == (-1 if x == K else -2)
        assert m.reify(args[3]) == -7
        tests["first"] += 1

    # At t arbitrary the free first program gives the open head t.
    def free(t):
        return (app(0, t, p, app(O, -1, 0), 0, K),)

    m = Calls()
    h, args = m.wh(leaf(iterate(free(-5), 1, LIT)))
    assert h == -5
    k = len(args)
    assert k == 10
    for extra in range(6):
        goal = state(I, K, (O, -4))
        for offset in (-1, 0, 1):
            t = lam(k+offset, delayed(extra, goal))
            out = iterate(free(t), 1+extra, LIT)
            if offset == 0:
                m, _, w = inspect(out)
                assert m.reify(w) == -4
                tests["exact"] += 1
            elif offset == 1:
                assert Calls().wh(leaf(out), (leaf(-8),))[0] == "binder"
                tests["over"] += 1
            else:
                # The trailing α is passed on to the target after
                # all the delays. At a header it becomes the head.
                pending(Calls(), leaf(out), 6)
                tests["under"] += 1


def stream():
    # Only the compared prefix needs to be written literally.
    for i, j in product(range(8), repeat=2):
        def build(n):
            t = -3
            for k in reversed(range(8)):
                t = pack(-2 if k == n else -1, t)
            return pack(-1, t)
        for k in (i, j):
            def entry(t):
                for _ in range(k+1):
                    t = (t, R)
                return Calls().reify(leaf((t, K)))
            assert (entry(build(i)) == entry(build(j))) == (i == j)
            assert Calls().reify(leaf((build(i), K))) == -1
            tests["stream"] += 1


if __name__ == "__main__":
    reader()
    first()
    stream()
    tests.update(stops)
    print(dict(sorted(tests.items())))
