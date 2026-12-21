"""Finite β replay for the shift in §200. Capped failures are UNKNOWN.

The clock uses literal De Bruijn terms. Use all fork directions separately
from any noncomputable limit. A small fixed SKI tree substitutes for h,
and the terminal word uses the constant classifier control of argument_row.
"""
from collections import Counter
from itertools import product

from argument_row import ALL, body, header
from cuts import D, I, O, app, lam
from inert_row import pending, tests as stops
from omega_row import K, R
from positive_row import shared
from recurrent import pack, pi
from replay import graft, shift
from self_row import A, code
from state_calls import Calls, leaf

tests = Counter()
PAIR = lam(2, pack(1, 0))
READ = pi(4, 1)
GET = pi(4, 2)
ZERO, ONE = R, K
HALF = body(ALL, K)
FIELD = (O, (HALF, HALF))


def syntax(bits, values):
    t = ("K", "I")
    for choice, marker in reversed(list(zip(bits, values, strict=True))):
        a = "K" if marker else "I"
        t = (a, t) if choice else (t, a)
    return code((("K", "I"), t))


def side(bits, j):
    return (1, 1)+bits[:j]+(1-bits[j],)


def select(t, bits, j):
    return app(t, READ, PAIR, I, ONE, ZERO, *((K, R)[k] for k in side(bits, j)))


def store(bits, flags):
    p = syntax(bits, (0,)*len(bits))
    for j, b in enumerate(flags):
        path = (0,)*4
        for direction in side(bits, j):
            path += (1,) if direction else (0, 1)
        p = graft(p, path, app(shift(b, 4), 1, 0))
    return p


def update(bits, f, rotate=False):
    flags = [select(1, bits, j) for j in range(len(bits))]
    hot = flags[-1]
    p = store(bits, [hot if rotate else ZERO, *flags[:-1]])
    x = app(hot, (FIELD, 0), (f, (1, GET)))
    return lam(2, app(0, A, p, x, 0))


def ordinary(bits, x):
    return (app(0, A, syntax(bits, (0,)*len(bits)), shift(x, 1), 0),)


def inspect(t):
    m = Calls()
    h, a = m.wh(leaf(t), (leaf(-1),))
    assert h == -1 and len(a) == 4 and m.reify(a[0]) == A and m.reify(a[3]) == -1
    return m, a


def abstract_field(t, depth=0):
    # A symbolic check with the whole closed field under a fresh binder.
    if t == FIELD:
        return depth
    if isinstance(t, int):
        return t
    return tuple(abstract_field(u, depth+(len(t) == 1)) for u in t)


def marked(t, p):
    open_t = (abstract_field(t),)
    want = (abstract_field(header(p, FIELD)),)
    assert shared(open_t) == want
    tests["symbolic"] += 1
    m, a = inspect(t)
    assert m.reify(a[1]) == p
    w, v = pending(m, a[2], 2)
    assert m.reify(v) == -1
    _, letter = pending(m, w, 2)
    h, v = m.wh(letter, (leaf(A), leaf(p), leaf(-8), leaf(-9)))
    assert h == -8 and not v


def clocks(bits):
    d = len(bits)
    zero = (0,)*d
    allclear = syntax(bits, zero)
    for pat in product((0, 1), repeat=d):
        p = syntax(bits, pat)
        assert shared(store(bits, [(ZERO, ONE)[b] for b in pat])) == p
        s = header(p, FIELD)
        for i, b in enumerate(pat):
            assert shared(select(s, bits, i)) == (ZERO, ONE)[b]
            tests["read"] += 1
        tests["tags"] += 1
    const = (I,)
    for f in (const, I):
        h = update(bits, f)
        for j in range(1, d+1):
            t = header(syntax(bits, (0,)*(d-j)+(1,)+(0,)*(j-1)), FIELD)
            for _ in range(j):
                t = (h, t)
            marked(t, allclear)
            tests["hits"] += 1
            if f == const:
                assert shared((h, t)) == ordinary(bits, I)
                tests["last"] += 1
        for x in (I, K, R, D):
            t = ordinary(bits, x)
            assert shared((t, GET)) == x
            assert shared((h, t)) == ordinary(bits, shared((f, x)))
            tests["transport"] += 1
    # Malformed inputs must lose all flags. No Boolean read on the raw input.
    h = update(bits, const)
    for t in (O, (O, O), I, D, K, R, (D, K), (I, O)):
        for _ in range(d):
            t = (h, t)
        assert shared((t, READ)) == allclear
        assert shared((h, t)) == ordinary(bits, I)
        tests["malformed"] += 1
    # Without the incoming zero, all ones is an extra fixed class.
    allset = syntax(bits, (1,)*d)
    u = update(bits, const, True)
    marked((u, header(allset, FIELD)), allset)
    assert shared((u, ordinary(bits, I))) == ordinary(bits, I)
    assert allclear != allset
    tests["rotation"] += 1


if __name__ == "__main__":
    for d in range(1, 5):
        for bits in product((0, 1), repeat=d):
            clocks(bits)
    tests.update(stops)
    print(dict(sorted(tests.items())))
