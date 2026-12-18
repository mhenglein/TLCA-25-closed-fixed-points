"""Exact beta paths for notes/stopped-products.md. No equality search."""
from collections import Counter
import json
from pathlib import Path
import runpy

p = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                       "regular-separation/probe.py"))
app, walk, I, lam, one, redex, need, omega = (
    p[k] for k in "app walk I lam one redex need omega".split())
lift = p["old"]["lift"]
stats = Counter()


def advance(t, pos):
    stats["checked_steps"] += 1
    return one(t, pos)


def at(t, pos):
    for i in pos:
        t = t[i]
    return t


def pair(a, b):
    return (app(0, lift(a, 1), lift(b, 1)),)


def successor(t):
    return lam(2, app(1, app(lift(t, 2), 1, 0)))


o = lam(2, 0)
nil = pair(o, I)
zero = pair(lam(2, app(1, 0)), nil)


def template(e, ix, jx):
    # p q a t y v = 5 4 3 2 1 0
    h = app(5, 5, 4, 3)
    g = app(4, 5, 4, 3)
    return lam(6, app(h, 2, app(3, e), app(h, ix, 1, app(g, jx), 0)))


pattern = template(None, None, None)
f = template(nil, successor(2), successor(2))
# p q a t = 3 2 1 0. Q(t) = t (lambda w.nil) zero.
g = lam(4, app(3, 3, 2, 1, successor(0),
               app(1, app(0, (nil,), zero)),
               app(2, 3, 2, 1, successor(0)), app(2, 3, 2, 1, 0)))


def j(payload):
    return (app(f, f, g, 0, o, app(0, payload), app(g, f, g, 0, o)),)


def matches(t, s=pattern):
    if s is None:
        return True
    if isinstance(s, int):
        return t == s
    return (isinstance(t, tuple) and len(t) == len(s)
            and all(matches(u, v) for u, v in zip(t, s)))


def price(t):
    if isinstance(t, int):
        return 0
    return max(int(matches(t)), sum(price(a) for a in t))


def mark(t):
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return (mark(t[0]),)
    return app(I, (mark(t[0]), mark(t[1])))


def erase(t, pos):
    if isinstance(t, int):
        return []
    prefix = [] if len(t) == 1 else [pos]
    return prefix + [q for j, u in enumerate(t) for q in erase(u, pos+(j,))]


def position(t, path):
    result = ()
    for i in path:
        if len(t) == 2:
            result += (1,)
        result += (i,)
        t = t[i]
    return result


def simulate(t, paths):
    tr = mark(t)
    need(price(tr) == 0, "bad starting pattern")
    base = tr
    for pos in erase(t, ()):
        base = advance(base, pos)
    need(base == t, "erasing marks")
    for path in paths:
        pos = position(t, path)
        t = advance(t, path)
        tr = advance(advance(tr, pos), pos)
        need(tr == mark(t), "marked step")
        need(price(tr) == 0, "pattern appeared")
    return t, tr


def block(term, path, n):
    paths = []
    for _ in range(n):
        here = path
        while not redex(at(term, here)):
            here += (0,)
        paths.append(here)
        term = advance(term, here)
        need(price(term) == 6, "premature or missing activation")
    return term, paths


def example():
    for t in (f, g, nil, zero):
        need(not any(redex(v) for _, v in walk(t)), "not normal")
    a, b = j(nil), j(zero)
    need(price(a) == price(b) == 3 and nil != zero, "initial cost")
    # The second end Q(o) is in the first child after the back.
    left, pl = block(a, (0, 1), 4)
    _, pq = block(left, (0, 1, 0, 0, 1, 1), 2)
    _, pr = block(b, (0,), 6)
    u, ut = simulate(a, pl+pq)
    need((u, ut) == simulate(b, pr), "different endpoints")
    need(price(u) == 6 and price(ut) == 0, "target costs")
    # An independently marked self-loop under a binder.
    simulate((app(0, omega),), [(0, 1)])
    return {"common_cost": price(u),
            "three_target_costs": [price(a), price(ut), price(b)]}


def mixed_stops():
    # Check pre-supply contractions as well as the weak head prefixes.
    seen = {j(nil): 0}
    active = list(seen)
    for _ in range(6):
        following = []
        for t in active:
            for pos, x in walk(t):
                if not redex(x):
                    continue
                inc = int(x[0] in (f, g) and x[1] == f)
                count = seen[t] + inc
                u = advance(t, pos)
                need(price(u) == 3 + 3*count, "block credits")
                if u in seen:
                    need(seen[u] == count, "distinct activation counts")
                else:
                    seen[u] = count
                    following.append(u)
        active = following
    stats["bounded_reducts"] = len(seen)
    stats["max_starts"] = max(seen.values())


if __name__ == "__main__":
    result = example()
    mixed_stops()
    print(json.dumps(dict(result, **stats), sort_keys=True))
