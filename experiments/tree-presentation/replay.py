"""Direct lambda checks for the two readings. No negative bounded search."""
from pathlib import Path
from runpy import run_path
import json

ops = run_path(str(Path(__file__).resolve().parents[1] / "regular-separation/probe.py"))
app, one, need, redex, I, K, omega = (
    ops[n] for n in ("app", "one", "need", "redex", "I", "K", "omega"))


def bind(names, t):
    for name in reversed(names.split()):
        t = name, t, None
    return t


def indices(t, env=()):
    if isinstance(t, str):
        return env.index(t)
    if isinstance(t, int):  # only inside closed parameters
        return t
    if len(t) == 3:
        return (indices(t[1], (t[0],) + env),)
    return tuple(indices(s, env) for s in t)


def steps(t, path, count):
    for _ in range(count):
        v, p = t, path
        for j in path:
            v = v[j]
        while not redex(v):
            need(isinstance(v, tuple) and len(v) == 2, "head stop")
            v, p = v[0], p + (0,)
        t = one(t, p)  # contraction checked also with fresh bound names
    return t


def pair(x, y):
    return bind("h", app("h", x, y))


def succ(t):
    return bind("b c", app("b", app(t, "b", "c")))


def P(t):
    return pair(I, t)


def Q(t):
    return pair(omega, t)


def tail(t, p="p", q="q"):
    return app(q, p, q, "a", t)


def stage(t, x, w, p="p", q="q"):
    return app(p, p, q, "a", t, app("a", x), w)


s = succ("t")
f = bind("p q a t y v", stage("t", P("t"),
         app("p", "p", "q", "a", s, "y", tail(s), "v")))
g = bind("p q a t", app(stage(s, Q("t"), tail(s)), tail("t")))
zero = bind("b c", "c")


def item(t, x):
    return stage(t, x, tail(t, f, g), f, g)


def label(x):
    return bind("a", item(zero, x))


def check_address(k):
    levels = [zero]
    for _ in range(k):
        levels.append(succ(levels[-1]))
    t = levels[-1]
    z = stage(t, P(t), app(item(succ(t), "x"),
                            app(item(succ(t), "y"), tail(t, f, g))), f, g)
    for j in reversed(range(k)):
        b = levels[j]
        z = stage(b, P(b), app(z, tail(b, f, g)), f, g)
    bridge = bind("x y a", z)
    count = 0
    for w in ("probe", omega, pair(K, "probe")):
        for right in (False, True):
            u, v = (P(t), w) if right else (w, Q(t))
            b = steps(indices(bind("probe", app(bridge, u, v))), (0,), 2)
            a = indices(bind("probe", label(w)))
            path = (0, 0)
            for _ in range(k):
                a = steps(a, path, 6)
                path += (1, 0)
            a = steps(a, path, 6)
            a = steps(a, path, 6) if right else steps(a, path + (1, 1), 4)
            need(a == b, f"arm {k} {right}")
            count += 1
    return count


d = bind("d x", app("d", "d", label(app("d", "d", "x"))))


def check_shift():
    count = 0
    for w in ("probe", omega, pair(I, "probe")):
        for _ in range(3):
            old = app(d, d, w)
            w = label(old)
            new = app(d, d, w)
            left = steps(indices(bind("probe", old)), (0,), 2)
            need(left == indices(bind("probe", new)), "inlined return")
            count += 1
    return count


if __name__ == "__main__":
    print(json.dumps(dict(addresses=list(range(6)),
                          open_or_divergent_arms=sum(check_address(i) for i in range(6)),
                          two_step_shifts=check_shift()), sort_keys=True))
