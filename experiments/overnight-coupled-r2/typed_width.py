"""§84. Type two copies together when the unrestricted columns fail.

Local derivation check and direct pair observations on small padded
forms. K selectors and lambda expressions are the actual beta syntax.
The proof about all displays is separate.
"""
from collections import Counter
from itertools import count

from box_words import ambiguous, number, plain, stats, words
from check import ap, counts, fst, i, lam, pair, parse, snd, step
from late_width import at, find, literal, probe, tagged, top
from two_directions import action, fire, head, trial
from zero_register import filtered


def table():
    # A row (X,u,Y,v) at T says that a lambda of type T must give
    # (Y,v) when its variable has (X,u). Singleton domains suffice.
    g = {"B": [("B", 0, "B", 0)], "H": [("H", 0, "T", 0)], "T": []}
    for s in (-1, 1):
        r, a, b = ("P", s), ("I", s), ("I", -s)
        g["T"].append((r, 0, "B", 0))
        g[a] = [("B", j, "B", j+s) for j in (-1, 0, 1)]
        g[r] = []
        for j, c in enumerate((a, b)):
            select, last = ("K", s, j), ("L", s, j)
            g[select] = [(a, 0, last, 0)]
            g[last] = [(b, 0, c, 0)]
            g[r].append((select, 0, c, 0))
    assert all(g.values()) and g["B"] == [("B", 0, "B", 0)]
    return g


def derivation(u, f, coeff):
    # Directions for choosing the type of a lambda in operator
    # position outside F. Every argument is checked recursively.
    g = table()
    h = u[0][0]
    assert h == u[0][1]
    root = number(u, count())

    def weight(v):
        return coeff.get(v[0][0], 0)

    def supplies(v, env, tag, q):
        w, t = weight(v), v[1]
        if lam(t):
            return q == w and all(
                supplies(t[0], ((ty, z),)+env, out, b)
                for ty, z, out, b in g[tag])
        return (tag, q) in offers(v, env)

    def offers(v, env):
        w, t = weight(v), v[1]
        if isinstance(t, int):
            tag, z = env[t]
            yield tag, z+w
        elif lam(t):
            # The remaining lambdas, including the selectors, are
            # checked with supplied types at the call site.
            tag = "H" if plain(v) == h else "B"
            if supplies(v, env, tag, w):
                yield tag, w
        else:
            for t0, _ in offers(t[0], env):
                for x, a, y, b in g[t0]:
                    if supplies(t[1], env, x, a):
                        yield y, w+b

    assert h[0][0][1][1][0] == f
    return supplies(root, (), "B", 0)


def interior(z):
    def clean(w):
        return tuple(j for j in top(w) if j != -1)
    return tuple(clean(w) for w in words(z))


def field(w):
    for loc in ((0, 0, 1, 0), (0, 1, 0)):
        w = action(w, loc)
        w = action(w, loc+(1,))
    return w


def swapped(f, copies):
    # Both register bodies occur in the first output. The shorter
    # path in the first argument cannot pay for the right steps.
    source = "(λv s.s (λz.v z) v) (λp.(λl.l) p)"
    t = parse(source)
    update = f"(λs.s (t {snd}) (λz.t {fst} z))"
    hh = f"λf r t.(t {fst}) ((t {snd}) (f (r r {update})))"
    h = step(ap(parse(hh), f))
    v = number(ap(h, h, t), count())
    hosts = set(x for w in words(at(v, (0,))) for x in w)

    def size(j):
        return 5 if j in hosts else 1

    def current(z, loc):
        z = head(z, loc)
        for _ in range(12):
            if plain(at(z, loc)) == i:
                return z
            z = action(z, loc+(0,))
        raise AssertionError("register budget exceeded")

    r = tagged(v, (1,))
    for loc in ((1, 0, 0, 1), (1, 0, 1)):
        # Head is lambda. Leave it and finish only the body.
        for _ in range(4):
            if plain(at(r, loc)) == i:
                break
            p = loc+(0,)
            while not lam(at(r, p+(0,))[1]):
                p += (0,)
            r = tagged(r, p)
    assert plain(r) == ap(h, h, pair(i, i))
    w = field(head(v))
    data = step(ap(parse("λt."+update), t))
    for loc in find(plain(w), ap(h, h, data)):
        for p in ((0, 1), (1,)):
            w = current(w, loc+(1, 0)+p)

    a = interior(r)
    y = top(at(v, (1, 1, 0))[0])
    assert top(w[0]).count(y[0]) == 2
    for q in literal(plain(r), w, copies):
        d = interior(q)
        marked = tuple(map(top, words(q)))
        active = filtered(a, d, interior(w)[0])
        test(plain(r), f, a, d, marked, active, size, True)
    return plain(r)


def positions(u):
    n = number(u, count())
    return tuple(at(n, (1, 0)+p+(0,))[0][0] for p in ((0, 1), (1,)))


def test(u, f, a, d, marked, active, size, swap):
    l, r = positions(u)
    assert derivation(u, f, {l: 1, r: -1})
    assert not derivation(u, f, {l: 1})
    stats["type and damage checks"] += 2
    assert active.issuperset(a[l]) and active.issuperset(a[r])
    if swap:
        assert -1 in marked[l] and Counter(d[l]) < Counter(a[l])
        assert len(d[l]) == 3 and len(a[l]) == 5
        assert d[l] == a[r] and len(d[r]) == 7
        stats["impossible separate comparisons"] += 1
    joined = [(a[l]+a[r], d[l]+d[r], True)]
    for j, (x, y, m) in enumerate(zip(a, d, marked, strict=True)):
        if j not in (l, r):
            joined.append((x, y, -1 in m))
    keep = []
    for x, y, star in joined:
        excess = sum(map(size, y))-sum(map(size, x))
        assert excess >= 0
        if active.issuperset(x):
            if star:
                assert excess > 0
            keep.append((x, y))
        stats["combined comparisons"] += 1
    aa, dd = zip(*keep)
    assert not ambiguous(aa, dd)[0]
    stats["zero forward spaces"] += 1


def trace(u, copies):
    l, r = positions(u)
    t = number(u, count())
    for j in range(7):
        w = field(head(t))
        v = top(w[0])
        assert v.count(l) == v.count(r) == 1
        base = plain(w)
        places = list(find(base, u[0]))
        assert len(places) == 2
        for p in places:
            reg = p[:-1]+(1, 0)
            w = head(w, reg+(0, 1))
            w = head(w, reg+(1, 0, 0))
            w = fire(w, reg+(1, 0))
        t = literal(u, w, copies)[j % 2]
        stats["two active visits"] += 1


if __name__ == "__main__":
    for m in (1, 2):
        f = probe(m)
        t, a, d, marked, keep, _, size = trial(f, m, False)
        test(t, f, a, d, marked, keep, size, False)
        trace(t, m)
        trace(swapped(f, m), m)
    assert counts["standard and diagonal probes"] == 12
    print("PASS", stats, "and 12 probes")
