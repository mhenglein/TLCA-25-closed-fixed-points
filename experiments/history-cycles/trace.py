"""Compact positive history cycles. Literal beta, Python 3.12."""
from collections import Counter
import json
from pathlib import Path
import runpy

base = Path(__file__).resolve().parents[1]
old = runpy.run_path(str(base / "regular-separation/probe.py"))
one, need, app, lam, I, O, redex = (
    old[k] for k in ("one", "need", "app", "lam", "I", "omega", "redex"))
lift = old["old"]["lift"]
K, E = lam(2, 1), lam(2, 0)
Q = lam(1, app(0, I, 0))
h = lam(3, app(0, app(2, 2, app(1, E)), app(1, K)))
counts = Counter()
front, child = (0, 0, 1, 1), (0, 1, 0, 0, 1, 1)
first, rest = (0, 0, 1), (0, 1)


def field(f, g, x, y=None):
    f, g, x = lift(f, 1), lift(g, 1), lift(x, 1)
    end = app(g, g, f, I, 0)

    def stage(u, v):
        return app(f, f, g, I, 0, app(0, u), v)

    v = end if y is None else app(stage(lift(y, 1), end), end)
    return (stage(x, v),)


def half(f, g):
    f, g = lift(f, 3), lift(g, 3)
    return lam(3, app(2, f, f, g, I, 0, app(0, app(2, Q, 1)),
                      app(2, g, g, f, I, 0)))


def other(f, g):
    return lam(2, field(lift(f, 2), lift(g, 2), app(1, 1, 0)))


def pair(x, y):
    return (app(0, lift(x, 1), lift(y, 1)),)


def stream(f, g):
    return lam(2, pair(0, app(1, 1, field(lift(f, 2), lift(g, 2), 0))))


def number(n):
    return lam(2, app(0, *([1]*n)))


def read(n, r):
    return app(number(n), K, app(h, h, r), E)


def code(n):
    # f = lambda r e i a w v. ...    g = lambda e r i a. ...
    z, d = stream(5, 4), half(5, 4)
    value = app(3, number(n), K, app(3, h, h, app(3, z, z, app(3, Q, d))), E)
    f = lam(6, app(5, 5, 4, 3, 2, app(2, value),
                   app(5, 5, 4, 3, 2, 1, app(4, 4, 5, 3, 2), 0)))
    a = other(2, 3)
    end = app(3, 3, 2, 1, 0)
    g = lam(4, app(2, 2, 3, 1, 0, app(0, app(1, a, a, I)), end, end))
    return f, g


def pushes(p, u, r):
    for _ in range(u):
        r = pair(p, r)
    return r


def worker(f, g, p, n, u):
    return lam(3, field(lift(f, 3), lift(g, 3), read(n, 1),
                        app(2, 2, pushes(p, u, 1), 0)))


def right(t):
    if isinstance(t, int):
        return 0
    if len(t) == 1:
        return right(t[0])
    return max(right(t[0]), 1+right(t[1]))


def normal(t, depth=0):
    if isinstance(t, int):
        return t < depth
    return not redex(t) and all(normal(c, depth+(len(t) == 1)) for c in t)


def at(t, path):
    for side in path:
        t = t[side]
    return t


def step(t, path):
    if not path:
        counts["beta"] += 1
        return one(t, ())
    i = path[0]
    return t[:i]+(step(t[i], path[1:]),)+t[i+1:]


def head(t, path, k):
    for _ in range(k):
        a, q = at(t, path), path
        while not redex(a):
            need(isinstance(a, tuple) and len(a) == 2, "stuck head")
            a, q = a[0], q+(0,)
        t = step(t, q)
    return t


def fire(t, path):
    t = head(t, path, 3)
    for a in ((0,)*7, (0, 0, 1, 1, 0), (0, 1, 0, 0, 0, 0)):
        t = step(t, path+a)
    return t


def reader(t, path, expected, limit):
    for k in range(limit):
        if at(t, path) == expected:
            counts["reads"] += 1
            return t
        t = head(t, path, 1)
    raise AssertionError("reader over budget")

# Sparse histories (219). Only the input gate has source numbers.
# Keep both kinds of bracket even at otherwise unnumbered binders.
def variables(t, depth=0, path=()):
    if isinstance(t, int):
        if t == depth:
            yield path
    else:
        for i, a in enumerate(t):
            yield from variables(a, depth+(len(t) == 1), path+(i,))


def below(labels, path):
    return {s[len(path):]: a for s, a in labels.items() if s[:len(path)] == path}


def follow(t, path, labels):
    body = at(t, path+(0, 0))
    binder = labels.get(path+(0,), ())
    result = below(labels, path+(0, 0))
    oldarg = below(labels, path+(1,))
    for slot in variables(body):
        tag = result.pop(slot, ()) + (("A", binder),)
        for s, a in oldarg.items():
            result[slot+s] = a
        result[slot] = tag + result.get(slot, ())
    result[()] = labels.get(path, ()) + (("R", binder),) + result.get((), ())
    outside = {s: a for s, a in labels.items() if s[:len(path)] != path}
    outside.update({path+s: a for s, a in result.items()})
    counts["labelled"] += 1
    return step(t, path), outside


def cycle(p, z, u, stop):
    paths = [q for q, _ in old["walk"](p)]
    alpha = {q: (j,) for j, q in enumerate(paths)}

    def opened(r, q, a):
        for k in range(u):
            for b in ((), (0,), (), (0,)*7, (0, 0, 1, 1, 0), (0, 1, 0, 0, 0, 0)):
                # Q D -> D I D first contracts at the call root.
                r, a = follow(r, q+front*k+b, a)
        return r, a

    power, words = opened(p, (), alpha)
    v, w = opened(app(z, z, p), (1,), {(1,)+q: a for q, a in alpha.items()})
    need(v == app(z, z, power), "left register")
    on_left = below(w, (1,)+front*u)
    on_right = {(1,)+q: a for q, a in alpha.items()}
    v = app(z, z, p)
    for i in range(u):
        for b in ((0,), ()):
            v, on_right = follow(v, rest*i+b, on_right)
    need(v == stop, "right register")
    on_right = below(on_right, rest*u+(1,)+front*u)
    expected = below(words, front*u)
    for q in paths[1:]:
        need(on_right[q] == alpha[q], "interior changed at register unfolding")
        need(on_left[q] == expected[q], "wrong interior at gate opening")
    need(on_right[()] != alpha[()], "missed root prefix")
    counts["interior_sites"] += len(paths)-1


def test(u, k):
    n = u*k
    f, g = code(n)
    d, a, z = half(f, g), other(f, g), stream(f, g)
    p, s = app(Q, d), app(a, a, I)
    b = lam(3, app(2, 1, 0, O))
    t = worker(f, g, p, n, u)
    need(all(normal(x) for x in (f, g, d, Q)), "not closed normal")

    def block(x, y=None):
        return field(f, g, x, y)

    def turn(r):
        return app(t, t, r, b)

    def power(j):
        x = p
        for _ in range(j):
            x = block(x)
        return x

    def w(j):
        r = app(z, z, power(j))
        for i in reversed(range(j)):
            r = pair(power(i), r)
        return r

    start, stop = w(0), w(u)
    cycle(p, z, u, stop)
    seed = turn(start)
    need(fire(p, ()) == block(p), "gate opening")
    need(head(s, (), 2) == block(s), "default")
    height = [right(x) for x in (seed, turn(stop))]
    before = counts["beta"]
    direct = head(seed, (), 3)
    need(direct == block(read(n, start), turn(pushes(p, u, start))), "turn")
    printed = head(block(seed), (0,), 6)
    for pos in ((0, 0, 0), (0, 1, 0, 0), (0, 1, 1, 0, 0), (0, 1, 1, 1, 0)):
        printed = step(printed, front+pos)
    need(printed == block(read(n, start), seed), "front program")
    reg = (0, 1)
    # The same return using two paths, with the first register stored.
    for i in range(u):
        printed = head(printed, child+reg+rest*i, 2)
        for j in range(i):
            direct = fire(direct, child+reg+rest*i+first+front*j)
        direct = fire(direct, child+reg+rest*u+(1,)+front*i)
    expected = block(read(n, start), turn(stop))
    need(direct == printed == expected, "beta join")
    price = counts["beta"]-before
    back = head(block(read(n, start)), (0, 1), 4)
    back = step(back, child+(0, 0))
    need(back == block(read(n, start), s), "back program")
    reader(read(n, start), (), power(n), 16*n+24)

    # Exact depths along the prescribed branch, at both starting terms.
    depths = []
    for r in (start, stop):
        x = turn(r)
        costs = []
        for j in range(k+2):
            x = head(x, (), 3)
            q = max(n-j*u, 0)
            reader(at(x, front), (), power(q), 16*n+24)
            x = at(x, child)
            costs.append(j+1+q)
        need(min(costs) == k+1, "wrong first hit")
        depths.append(costs)
    need(depths[0] == depths[1], "early and late costs")
    return [u, k, height, price, depths[0]]


if __name__ == "__main__":
    cases = [test(2, 1), test(2, 3), test(3, 2)]
    need(cases[0][2:4] == cases[1][2:4], "comparison inflated")
    print(json.dumps({"cases": cases, **counts}, indent=2))
