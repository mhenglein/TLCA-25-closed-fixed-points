"""Local β calculations for the open shift and tests (6) and (7)."""
from collections import Counter
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
lib = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, one, walk, redex, need, I, K, omega = (
    lib[k] for k in ("app", "lam", "one", "walk", "redex", "need",
                     "I", "K", "omega"))
lift = lib["old"]["lift"]
snd = lam(2, 0)
counts = Counter()
field = (0, 1)


def pair(t, u):
    return (app(0, lift(t, 1), lift(u, 1)),)


def succ(t):
    return lam(2, app(1, app(lift(t, 2), 1, 0)))


def forest(r, p):
    # A123 with finite sample index programs. p is a whole field.
    f = lam(5, app(4, 4, 3, 2, app(lift(r, 5), app(2, I, I)),
                   app(4, 4, 3, succ(2), 1, app(3, 4, 3, succ(2)), 0)))
    g = lam(3, app(2, 2, 1, succ(0), app(lift(r, 3), app(0, I, I, I)),
                   app(1, 2, 1, succ(0)), app(1, 2, 1, 0)))
    return app(f, f, g, snd, p, app(g, f, g, snd))


def label(x):
    return (forest(0, app(0, lift(x, 1))),)


def at(t, path):
    for i in path:
        t = t[i]
    return t


def reach(t, path, target, bound=80):
    for _ in range(bound):
        u = at(t, path)
        if u == target:
            return t
        p = path
        while isinstance(u, tuple) and len(u) == 2 and not redex(u):
            p += (0,)
            u = u[0]
        need(redex(u), "blocked before advertised head stop")
        t = one(t, p)
        counts["checked contractions"] += 1
    raise AssertionError("head budget exhausted")


def normal(t):
    for _ in range(200):
        pos = next((p for p, u in walk(t) if redex(u)), None)
        if pos is None:
            return t
        t = one(t, pos)
        counts["checked contractions"] += 1
    raise AssertionError("normalization budget exhausted")


def trial(paired):
    def layer(x):
        return pair(app(omega, app(x, K)), label(x)) if paired else label(x)

    def shift(r):
        return (app(app(0, snd) if paired else 0, lift(r, 1)),)

    def power(x, k):
        for _ in range(k):
            x = layer(x)
        return x

    def step(x, r):
        reach(app(shift(r), layer(x)), (), forest(r, app(r, x)))
        counts["open and closed shift instances"] += 1

    for r in (0, K, omega, app(1, 0)):
        for x in (1, omega, pair(1, 0), I):
            step(x, r)

    # N r_j, using Church numerals and the indicated fixed-point unfolding.
    base = (I,)
    receiver = lam(2, succ(app(3, 3, 1)))
    rec = lam(2, app(0, pair(I, receiver) if paired else receiver, snd))
    r, n = base, snd
    for j in range(9):
        need(normal(app(rec, rec, r)) == normal(n), "wrong index")
        counts["decoded indices"] += 1
        n, r = succ(n), shift(r)

    # R at 1, input y at 0. Descend only through old fields, never
    # contracting any R-headed application or running the list programs.
    for k in range(1, 5):
        p = [(app(2, power(0, k)),)]
        for _ in range(k):
            p.append(shift(p[-1]))
        for y in (0, I, omega):
            x = power(y, k)
            t = app(p[-1], x)
            for i in reversed(range(k)):
                t = reach(t, field * (k-i-1),
                          forest(p[i], app(p[i], power(y, i))))
            rhs = app(1, x)
            t = reach(t, field * k, rhs)
            for r in p[:-1]:
                rhs = forest(r, rhs)
            need(t == rhs, "failed depth equation")
            counts["finite image equations"] += 1

    # Probe each of n projection solutions and a counter-control.
    for n in range(1, 6):
        c = lam(2, app(1, *([0] * n)))
        d = (I,)
        q = (forest(c, app(d, 0)),)
        for i in range(n + 1):
            y = lam(n, i) if i < n else lam(n + 1, 0)
            x = layer(y)
            m = app(x, snd) if paired else x
            left = reach(app(m, q), (), forest(q, app(q, y)))
            left = reach(left, field, forest(c, app(d, y)))
            right = reach(forest(q, app(m, c)), field, forest(c, app(c, y)))
            a = normal(at(left, field * 2))
            b = normal(at(right, field * 2))
            need((a == b) == (i < n), "wrong old fields")
            if i < n:
                need(a == I, "wrong projection result")
                # The last path enters the displayed binder to normalize.
                need(left == forest(q, forest(c, app(d, y))), "left shape")
                need(right == forest(q, forest(c, app(c, y))), "right shape")
                counts["predecessor tests at projections"] += 1
            else:
                counts["unequal normal fields"] += 1


for variant in (False, True):
    trial(variant)
print(json.dumps(counts, sort_keys=True, indent=2))
