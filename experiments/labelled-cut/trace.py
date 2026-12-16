"""Labelled reductions for the cut test. No enumeration of solutions."""
from itertools import count
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
probe = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
one, need, app, lam, I, K, omega = (
    probe[k] for k in ("one", "need", "app", "lam", "I", "K", "omega"))
steps = 0


def label(t, numbers):
    n = next(numbers)
    return (n,), t if isinstance(t, int) else tuple(label(c, numbers) for c in t)


def plain(t):
    v = t[1]
    return v if isinstance(v, int) else tuple(map(plain, v))


def at(t, p):
    for j in p:
        t = t[1][j]
    return t


def pref(w, t):
    return w+t[0], t[1]


def lift(t, n, d=0):
    w, v = t
    if isinstance(v, int):
        return w, (v+n if v >= d else v)
    return w, tuple(lift(c, n, d+(len(v) == 1)) for c in v)


def sub(t, u, d=0):
    w, v = t
    if isinstance(v, int):
        if v == d:
            return pref(w, lift(u, d))
        return w, v-(v > d)
    return w, tuple(sub(c, u, d+(len(v) == 1)) for c in v)


def contract(t, p):
    w, v = t
    if p:
        i = p[0]
        return w, v[:i]+(contract(v[i], p[1:]),)+v[i+1:]
    (b, (body,)), arg = v
    return pref(w+(("R", b),), sub(body, pref((("A", b),), arg)))


def step(t, p):
    global steps
    u = contract(t, p)
    need(plain(u) == one(plain(t), p), "independent substitution mismatch")
    steps += 1
    return u


def head(t, p=()):
    while not probe["redex"](plain(at(t, p))):
        need(len(at(t, p)[1]) == 2, "missing redex")
        p += (0,)
    return step(t, p)


def sources(t):
    return set().union(*(depth(w) for w in words(t)))


def words(t):
    yield t[0]
    if isinstance(t[1], tuple):
        for c in t[1]:
            yield from words(c)


def depth(w, memo=None):
    if memo is None:
        memo = {}
    if id(w) not in memo:
        out = {}
        for a in w:
            if isinstance(a, int):
                out.setdefault(a, 0)
            else:
                for k, n in depth(a[1], memo).items():
                    out[k] = max(out.get(k, 0), n+1)
        memo[id(w)] = out
    return memo[id(w)]


def duplicate(z):
    # Constant print and index. The label variable a is free index 0.
    # In f the five bindings are f,g,t,y,z in that order.
    def gen(printing):
        fresh = app(3, 4, 3, 2)
        carry = app(4, 4, 3, 2, 1, fresh, 0)
        return lam(5, app(4, 4, 3, 2, app(5, printing), carry))

    f = gen(I)
    altered = gen(app(lam(2, I), 1, 0))
    g = lam(3, app(2, 2, 1, 0, app(3, I), app(1, 2, 1, 0), app(1, 2, 1, 0)))
    terminal = app(g, f, g, I)
    m = app(I, app(0, z))
    y = app(app(f, f, g, I, app(0, z), terminal), terminal)
    t = label(app(altered, f, g, I, m, y), count())
    early_m = at(step(t, (0, 1)), (0, 1, 1))
    early_y = at(t, (1, 0, 0, 1, 1))
    nm, ny = at(t, (0, 1))[0][0], at(t, (1,))[0][0]
    direct = t
    for _ in range(2):
        direct = head(direct, (0,)*10+(0, 1, 1))
    need(plain(direct) == app(f, f, g, I, m, y), "prefix")
    other = t
    for _ in range(5):
        direct, other = head(direct), head(other)
    front = (0, 1, 1)
    wm, wy = (1, 0, 0, 1), (1, 1)
    need({nm, ny} <= sources(at(other, front)), "buried copies")
    need(nm in depth(at(other, wm)[0]) and ny in depth(at(other, wy)[0]), "old slots")
    other = step(other, wm)
    need(at(other, wm+(1,)) == early_m, "changed front histories")
    need(at(other, wy+(0, 0, 1, 1)) == early_y, "changed tail histories")
    direct = step(direct, wm)
    for _ in range(2):
        other = head(other, front)
    need(direct == other, "labelled square")


def opening(tree):
    sigma = lam(3, app(2, 0, app(1, 0)))
    u = lam(1, app(0, I, I, I))
    q = lam(1, app(0, I, 0))

    def code(v):
        if isinstance(v, str):
            return app(1, K if v == "k" else sigma)
        return app(*(code(c) for c in v))

    e = lam(2, app(code(tree), app(1, app(0, u, I), q, 0)))
    p = app(q, e)
    t = label(p, count())
    missing = {t[0][0], at(t, (0, 0))[0][0]}
    active = sources(t)-missing
    binder = at(t, (0,))[0][0]
    for _ in range(3):
        t = head(t)
    for _ in range(400):
        if plain(at(t, (1,))) == p:
            break
        t = head(t, (1,))
    child = at(t, (1,))
    need(plain(child) == p, "literal child")
    qhist = depth(at(child, (0,))[0])
    need(sources(child).isdisjoint(missing), "outer number entered child")
    need(set(qhist) | {binder} == active, "incomplete coverage")
    return len(active), qhist[binder]


def main():
    for z in (omega, K, app(I, omega), app(I, 1)):
        duplicate(z)
    dup = steps
    trees = ["s", "k", ("s", "k"), ("k", "s"), (("s", "k"), "k"),
             ("k", ("k", "s")), (("s", "s"), ("k", "k"))]
    data = list(map(opening, trees))
    print(json.dumps(dict(steps=steps, duplicate_steps=dup, active_and_gain=data),
                     sort_keys=True))


if __name__ == "__main__":
    main()
