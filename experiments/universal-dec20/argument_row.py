"""Argument and word controls for §§193–196. Budget failures are UNKNOWN.

These use the normal V in (487) for (553) and a different direct V for
(548). The stand-ins for ℒ are constant and identity. Neither implements
the self-referential kernel. No guarded-contraction test is claimed.
"""
from collections import Counter
from itertools import product

from cuts import D, I, O, app, lam, redexes
from inert_row import J, pending, tests as budget
from omega_row import K, LIT, R, driver
from one_state import head
from positive_row import shared
from recurrent import count, fire, pack
from replay import at, shift
from self_row import A, code, ski
from state_calls import Calls, leaf

tests = Counter()
P0 = lam(4, 0)
ALL = (I,)
E = lam(2, I)


def cells(w, *labels):
    for a in reversed(labels):
        w = app(O, w, a)
    return w


def state(u):
    return ((shift(u, 1), 0),)


def direct():
    # Fixed positive surrogate for the tester in (548).
    k = pack(LIT, I)
    b = pack(app(0, I, E), (ALL, (1, k)))
    v = state((O, cells((1, k), k, k, b)))
    for i, g in product((1, 2), (O, (O, O))):
        d = (cells((0, 0), *([k]*i)),)
        w = (d, d)
        s = state((O, cells(w, k, k, k)))
        assert head((s, k), (), 1) == cells(w, *([k]*4))
        b0 = lam(2, (g, app(0, v, 0)))
        t = fire(((v,), b0), ())
        t = fire(((t,), s), ())
        # Right under v: strip Ω; traverse two C cells to the changed letter.
        r = (0, 0, 1)+(0, 1)*2
        t = head(t, r+(1, 0, 0, 1), 2)
        t = head(t, r+(1, 0, 0, 1, 1), 2)
        t = fire(t, r+(1, 0, 1))
        t = fire(t, r+(0, 1))
        out = state((O, cells(w, k, k, pack((g, I), I), *([k]*4))))
        assert t == out
        for j in range(0, 4, i):
            s = fire(s, (0, 0, 1)+(0, 1)*(3+j))
        assert (s == t) == (g == O)
        tests["direct"] += 1
        # The second-order spelling may differ but the same tree is obtained.
        u = (O, w)
        assert state(u) != u
        assert fire(state(state(u)), (0,)) == state(u)
    # A display without the earlier omission need not be constant in v.
    other = (app(O, (0, K), 0),)
    assert fire(state(other), (0,)) == other
    assert at(other, (0, 0, 1, 0)) == 0


def c(h, z):
    return lam(4, app(3, shift(z, 4), P0, shift(h, 4), 1))


def header(p, u):
    return (app(0, A, shift(p, 1), (shift(u, 1), 0), 0),)


def table(l):
    # f,a,p,z,t,m. The fourth argument is not used.
    k = c(LIT, (l, I))
    w = (1, k)
    b = c(0, (l, w))
    h = lam(6, header(3, (O, cells(w, b))))
    p = code((ski(h), "I"))
    assert not list(redexes(p))
    return k, p


def body(l, y):
    return (cells((0, 0), c(LIT, (l, pack((0, 0), (J, y))))),)


def read_letter(m, let):
    marker = [leaf(-3), leaf(-4), leaf(-5), leaf(-6)]
    h, a = m.wh(let, marker)
    assert h == -3 and len(a) == 4
    assert m.reify(a[1]) == P0 and m.reify(a[3]) == -5
    h, a0 = m.wh(let, [leaf(A), *marker[1:]])
    assert h == -5 and not a0
    tests["selectors"] += 1
    return a[2], a[0]


def check_h(m, obj, g):
    if g == O:
        last, = pending(m, obj, 1)
    else:
        extra, last = pending(m, obj, 2)
        assert pending(m, extra, 0) == []
    assert m.reify(last) == I


def calls():
    for l in (ALL, I):
        k, p = table(l)
        for y, g in product((I, K, R, D), (O, (O, O))):
            a = body(l, y)
            w = a, a
            assert fire(w, ()) == cells(w, c(LIT, (l, pack(w, (J, y)))))
            s = header(p, (O, w))
            m = Calls()
            h, args = m.wh(leaf(app(s, s, app(driver(g), I, I))), (leaf(-2),))
            assert h == -2 and len(args) == 4
            assert m.reify(args[0]) == A and m.reify(args[1]) == p
            assert m.reify(args[3]) == -2
            updated, v = pending(m, args[2], 2)
            assert m.reify(v) == -2
            sx, b = pending(m, updated, 2)
            first, data = read_letter(m, b)
            check_h(m, first, g)
            if l == ALL:
                assert m.reify(data) == I
            else:
                pending(m, data, 2)
            w0, k0 = pending(m, sx, 2)
            first, data = read_letter(m, k0)
            check_h(m, first, O)
            assert m.reify(data) == I
            _, original = pending(m, w0, 2)
            first, data = read_letter(m, original)
            check_h(m, first, O)
            # At the opened letter the constant surrogate identifies all
            # y. The identity surrogate leaves an actual pair instead.
            if l == ALL:
                assert m.reify(data) == I
            else:
                h0, args0 = m.wh(data, (leaf(-7),))
                assert h0 == -7 and len(args0) == 2
                assert m.reify(args0[1]) == pack(y)
            tests["calls"] += 1
            # Compare at r=I without ever normalizing Ω or the whole state.
            let = leaf(fire((a, I), ())[1])
            _, data = read_letter(m, let)
            expected = I if l == ALL else pack(I, pack(y))
            assert m.reify(data) == expected
            if l == I:
                assert shared(app(expected, R, I)) == y
                tests["read_back"] += 1
            else:
                tests["lost"] += 1


if __name__ == "__main__":
    direct()
    calls()
    tests.update(budget)
    tests.update(count)
    print(dict(sorted(tests.items())))
