"""Running stream calls and separately stored halves. Python 3.12."""
from collections import Counter
import json
from pathlib import Path
import runpy

p = runpy.run_path(str(Path(__file__).resolve().parents[1]
                      / "regular-separation/probe.py"))
app, lam, I, omega, one, need, walk, redex = (
    p[k] for k in ("app", "lam", "I", "omega", "one", "need", "walk", "redex"))
lift = p["old"]["lift"]
stats = Counter()
k0, k1, k2 = (lam(3, i) for i in (2, 1, 0))
zero = lam(2, 0)


def normal(t):
    return not any(redex(u) for _, u in walk(t))


def step(x, pos):
    stats["contractions"] += 1
    return one(x, pos)


def head(x, count):
    for _ in range(count):
        pos, u = (), x
        while not redex(u):
            need(isinstance(u, tuple) and len(u) == 2, "no head redex")
            pos, u = pos+(0,), u[0]
        x = step(x, pos)
    return x


# f, g are open in the wrapper variable.
f = lam(5, app(4, 4, 3, 2, app(5, app(2, k0)),
               app(4, 4, 3, app(2, k2), 1, app(3, 4, 3, app(2, k2)), 0)))
g = lam(3, app(2, 2, 1, app(0, k2), app(3, app(0, k1)),
               app(1, 2, 1, app(0, k2)), app(1, 2, 1, 0)))


def tail(r):
    return app(g, f, g, r)


def stage(r, x, t=None):
    return app(f, f, g, r, app(0, x), tail(r) if t is None else t)


def label(s, x):
    return (stage(lift(s, 1), lift(x, 1)),)


def compare(r):
    a, b, n = (app(r, k) for k in (k0, k1, k2))
    target = stage(r, a, app(stage(n, b), tail(r)))
    need(head(stage(r, b), 5) == target, "front")
    need(stage(r, a, head(tail(r), 3)) == target, "back")
    stats["link_diamonds"] += 1


def gate(h, b):
    index = app(2, lift(h, 4), lift(h, 4), zero)
    d = lam(4, app(2, f, f, g, index, app(0, app(3, 3, 2, 1)),
                   app(2, g, f, g, index)))
    x = app(d, d, I, b)
    need(normal(d), "gate half")
    need(all(u != app(h, h) for _, u in walk(app(d, d, I))),
         "stream already running")
    expected = label(app(h, h, zero), x)
    actual = head(x, 3)
    # Only the four administrative identities outside the payload.
    for pos in ((0, 0, 0, 0, 0, 0), (0, 0, 0, 1, 0, 0),
                (0, 1, 0, 0, 0), (0, 1, 1, 0, 0)):
        actual = step(actual, pos)
    need(actual == expected, "open gate")
    stats["gates"] += 1


def self_link():
    # S(p)=A A p, W(t)=theta (lambda p.<S(p),S(p),t>).
    a = lam(2, label(0, app(1, 1, 0)))
    half = lam(2, app(0, app(1, 1, 0)))
    choice = app(a, a, 0)
    fun = (lam(1, app(0, lift(choice, 1), lift(choice, 1), 2)),)
    w = app(half, half, fun)
    sw = app(a, a, w)
    need(head(sw, 2) == label(w, sw), "open choice")
    for sel, target in ((k0, sw), (k1, sw), (k2, 0)):
        need(head(app(w, sel), 7) == target, "one-stage open prefix")
        stats["open_projections"] += 1
    return w


def succ(n):
    return lam(2, app(1, app(lift(n, 2), 1, 0)))


# A small normal program for the marking test only. It does not enumerate proofs.
code = app(0, I, I)
half = lam(2, app(code, app(1, 1, succ(0))))
run = app(half, half)


def unfold(q):
    return (app(code, app(lift(q, 1), succ(0))),)


def cut(depth):
    # Free tail at de Bruijn index zero.
    t = (1,)
    for _ in range(depth):
        t = unfold(t)
    return t


def packet(depth, core):
    for _ in range(depth):
        core = unfold(core)
    return core


def fire(u, prefix, count):
    for j in range(count):
        u = step(u, prefix + (0, 1, 0)*j)
    return u


def replay(before, left, right):
    # Duplicate a partially unfolded bare call under an extra binder.
    duplicate = lam(2, app(0, 1, 1))
    n = before+max(left, right)+1
    u = fire(app(duplicate, run), (1,), before)
    u = step(u, ())
    v = step(app(duplicate, cut(n)), ())
    for pos, count in (((0, 0, 1), left), ((0, 1), right)):
        u = fire(u, pos+(0, 1, 0)*before, count)
    terms = [packet(before+j, run) for j in (left, right)]
    need(u == (app(0, *terms),), "moved call")
    read = [packet(before+j, cut(n-before-j)) for j in (left, right)]
    need(v == (app(0, *(lift(t, 1) for t in read)),), "wrong open cut")
    stats["cut_paths"] += 1


if __name__ == "__main__":
    need(normal(f) and normal(g) and normal(half), "generators")
    w = self_link()
    for s in (1, app(1, k2), lift(w, 1), omega):
        compare(s)
    for h in (half, 0):
        for b in (I, k0, k1, omega, run):
            gate(h, b)
    for i in range(4):
        for j in range(4):
            for k in range(4):
                replay(i, j, k)
    print(json.dumps(stats, indent=2, sort_keys=True))
