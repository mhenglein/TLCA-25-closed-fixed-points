"""Shape and replay checks for §§218–221.

Small finished forests use normal variable-headed endpoint programs.
No test implements the self-referential kernel. Finite misses are UNKNOWN.
"""
from collections import Counter
from itertools import product

from argument_row import cells
from cuts import D, I, O, app, lam
from omega_row import K, LIT, R
from recurrent import pack
from replay import at, nodes, shift, step
from selector_tables import letter, state
from stage_control import numeral

tests = Counter()
J0 = lam(2, (1, 0))
R0 = lam(2, app(0, J0, 1))
Q0 = (I,)
SITE = -1


def seed(x, y):
    def v(t):
        return lam(3, (0, app(2, 2, shift(t, 3), R0, Q0)))
    return v(x), v(y)


def three(t):
    for _ in range(3):
        if isinstance(t, int) or len(t) != 1:
            return False
        t = t[0]
    return not isinstance(t, int) and len(t) == 2 and t[0] == 0


def suc(t):
    return lam(2, app(1, app(t+2, 1, 0)))


def forest(old, k):
    # f and g use an open letter, bound on return. The placeholders
    # stand only for closed payloads. The exceptional old pair keeps r.
    f, g, t, y, z, a = 4, 3, 2, 1, 0, 5
    tail = app(f, f, g, suc(t), y, app(g, f, g, suc(t)))
    f0 = lam(5, app(f, f, g, t, (a, app(t, I, I, I)), (tail, z)))
    f, g, t, a = 2, 1, 0, 3
    nxt = app(f, f, g, suc(t), (a, app(t, I, I, K)), app(g, f, g, suc(t)))
    g0 = lam(3, app(nxt, app(g, f, g, t)))

    def prefix(j, length):
        g = app(g0, f0, g0, numeral(j))
        data = shift(old, 1) if not length else SITE
        rest = (prefix(j+1, length-1), g) if length else g
        return app(f0, f0, g0, numeral(j), (0, data), rest)
    return (prefix(0, k),)


def fill(t, x):
    if t == SITE:
        return x
    return t if isinstance(t, int) else tuple(fill(c, x) for c in t)


def count_sites(t):
    if isinstance(t, int):
        return 0
    return int(len(t) == 2 and all(three(c) for c in t)) + sum(
        count_sites(c) for c in t)


def targets():
    inner = seed(O, I)
    for k, j, depth in product(range(3), range(3), range(4)):
        z = letter(LIT, forest(pack((0, 0), forest(SITE, j)), k))
        half = (cells((0, 0), z),)
        prefix = letter(LIT, forest(SITE, k))
        w = cells((half, half), *([prefix]*depth))
        for t in (w, (O, w), state(I, K, (O, w))):
            assert count_sites(t) == 0
            holes = sum(at(t, p) == SITE for p in nodes(t))
            for x in (seed(I, O), seed(inner, I), seed((O, inner), inner)):
                obs = count_sites(fill(t, x))
                assert obs == holes*count_sites(x)
                tests["seeds"] += obs
                tests["terms"] += 1
            tests["holes"] += holes
    # The guard is essential. Retain the same seed at the bare word.
    assert count_sites((O, inner)) == 1
    tests["outside"] += 1


def replay():
    # Q = λj.I, hence H = I. At one stage keep the bound label on
    # the successor slot, then cut that slot at a free variable.
    for s, t in product((I, K, R, O, seed(K, O)), repeat=2):
        u = seed(s, t)
        nxt = step(u, ())
        assert nxt == lam(2, (0, app(seed(t, t), s, R0, Q0)))
        cut = lam(2, (0, app(lam(2, (0, -1)), s, R0, Q0)))
        term = app(cut, t, R0, Q0)
        for _ in range(18):
            if term == -1:
                break
            p = ()
            cursor = term
            while len(cursor[0]) == 2:
                p += (0,)
                cursor = cursor[0]
            term = step(term, p)
        assert term == -1
        tests["replays"] += 1


def curry():
    # One direct contraction in each half recovers the written W_a
    # with a formal list operation and first label.
    for j in (I, O, (I,), seed(I, K)):
        for ell in (I, (I,), O, seed(K, D)):
            def body(w):
                return cells(w, letter(LIT, (ell, pack(w, j))))
            f = (body(0),)
            a = ((f, (0, 0)),)
            cur = (a, a)
            out = step(step(cur, (0, 0)), (1, 0))
            half = (body((0, 0)),)
            assert out == (half, half)
            tests["curry"] += 1


if __name__ == "__main__":
    targets()
    replay()
    curry()
    print(dict(sorted(tests.items())))
