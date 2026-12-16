"""§89. Recover the order of transmissions, keeping matching coordinates.

Each input node has its own name. A list of contributions ends in the
unchanged survivor. Check the labelled erasure against ordinary beta.
"""
from collections import Counter
from itertools import count, product

from box_words import lift, plain, words
from check import ap, counts, i, ident, lam, parse, sub
from direct_words import find, sides
from late_width import build, lab, probe
from origin_cycles import at
from return_rates import pending

stats = Counter()


def label(t, names):
    a = next(names)
    return ((a, ""),), t if isinstance(t, int) else tuple(label(c, names) for c in t)


def put(w, t):
    return w+t[0], t[1]


def fill(t, v, n=0):
    w, u = t
    if isinstance(u, int):
        if u == n:
            return put(w, lift(v, n))
        return w, u-(u > n)
    return w, tuple(fill(c, v, n+lam(u)) for c in u)


def send(w, symbol):
    return tuple((s, a+symbol) for s, a in w)


def fire(t, loc):
    a, u = t
    if loc:
        return a, tuple(fire(c, loc[1:]) if j == loc[0] else c
                        for j, c in enumerate(u))
    (r, (m,)), v = u
    ans = put(a+send(r, "R"), fill(m, put(send(r, "A"), v)))
    assert plain(ans) == sub(plain(m), plain(v))
    stats["checked steps"] += 1
    return ans


def enter(t, n, loc=()):
    for _ in range(n):
        path = loc
        v = at(t, loc)[1]
        while not lam(v[0][1]):
            path += (0,)
            v = v[0][1]
        t = fire(t, path)
    return t


def fast(b, copies):
    z = "(r "+" ".join([ident]*3)+" r (b t) v)"
    w = parse("λb r t v s.s "+" ".join(lab(ident, z, s, copies) for s in sides))
    # H = λx y q.q W
    return (((ap(0, sub(w[0], b)),),),)


def paths(copies, directions):
    p, gate = build(copies)
    b, _ = pending(p, gate)
    h = fast(b, copies)
    start = ap(h, i, i, i, h, p, i)
    d = a = label(start, count())
    head = (0,)*6
    src = at(a, head)[0][-1][0]
    for bit in directions:
        d = enter(d, 7)
        loc = (0, 1, 0) if bit else (0, 0, 1, 0)
        stage = enter(enter(at(d, loc), 1), 1, (1,))
        d = fire(at(stage, (0, 1, 1)), (0, 1))
        pos = (0, 1)
        for path in list(find(plain(at(a, pos)), p)):
            a = enter(a, 3, pos+path)
    assert plain(d) == plain(a)
    assert at(a, head)[0] == ((src, ""),)
    return d, a, src, head


def rank(w, pattern, q, penalty=100):
    # Read backwards from the specified final phase q.
    n = len(pattern)
    best = 0
    for _, s in w:
        val = 0
        for j, c in enumerate(reversed(s)):
            val += 1 if pattern[(q-1-j) % n] == c else -penalty
        best = max(best, val)
    return best


def check(copies, directions):
    d, a, src, head = paths(copies, directions)
    k = len(directions)
    h = {v for s, v in at(d, head)[0] if s == src}
    for w in ("RRAAA", "RRARA"):
        assert w*k in h, h
        stats["scalar witnesses"] += 1
    for pattern in ("AAR", "ARR", "AARARR"):
        best = peak = 0
        for x, y in zip(words(d), words(a), strict=True):
            assert x[-1][1] == y[-1][1] == ""
            if any(s for _, s in x):
                for q in range(len(pattern)):
                    value = rank(x, pattern, q)
                    peak = max(peak, value)
                    best = max(best, value-rank(y, pattern, q))
        if pattern == "AAR":
            assert peak == best == 5 < 3*k
            stats["order failures"] += 1
        else:
            # A long finite transmission into the data. It does not
            # increase with k. These tests alone miss the short cycles.
            assert best == 9
            stats["other failures" if 9 < 3*k else "missed failures"] += 1


def protected(copies):
    p, gate = build(copies)
    _, locs = pending(p, gate)
    t = label(p, count())
    binder = (0, 0, 0)
    src = at(t, binder)[0][-1][0]
    for k, bit in enumerate((0, 1, 0, 1, 1), 1):
        t = at(enter(t, 3), locs[bit])
        assert plain(t) == p
        edges = {v for s, v in at(t, binder)[0] if s == src}
        for letters in product("AR", repeat=k):
            # Start at I. This rotates the required pattern by one.
            assert "".join(j+"RA" for j in letters) in edges
            stats["protected loops"] += 1


if __name__ == "__main__":
    for m in (1, 2):
        probe(m)
        protected(m)
        for route in ((0, 1), (1, 1, 0), (0, 1, 1, 0)):
            check(m, route)
    assert counts["standard and diagonal probes"] == 12
    print("PASS", stats, "and 12 probes")
