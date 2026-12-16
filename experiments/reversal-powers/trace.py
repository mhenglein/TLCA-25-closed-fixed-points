"""OR-labelled driver openings, with independent unlabelled substitution."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import runpy

p = runpy.run_path(str(Path(__file__).resolve().parents[1]
                      / "regular-separation/probe.py"))
app, lam, I, O, need, one, walk = (
    p[k] for k in ("app", "lam", "I", "omega", "need", "one", "walk"))
counts = Counter()
yes, no = lam(2, 1), lam(2, 0)
P = lam(2, app(O, app(1, 1, 0)))
D = lam(3, app(O, app(1, app(2, 2, yes, app(2, 2, no, 0)), 0)))
labelled_identity = (0, ((1, 0),))


def paint(t, marked=(), path=()):
    if isinstance(t, int):
        return int(path in marked), t
    return (int(path in marked),
            tuple(paint(c, marked, path+(j,)) for j, c in enumerate(t)))


def erase(t):
    u = t[1]
    return u if isinstance(u, int) else tuple(erase(c) for c in u)


def colour(t, bit):
    return t[0] | bit, t[1]


def apply(f, *args):
    for x in args:
        f = (0, (f, x))
    return f


def at(t, path):
    for j in path:
        t = t[1][j]
    return t


def shift(t, n, i=0):
    b, u = t
    if isinstance(u, int):
        return b, u+n if u >= i else u
    return b, tuple(shift(c, n, i+(len(u) == 1)) for c in u)


def plug(t, arg, i=0):
    b, u = t
    if isinstance(u, int):
        if u == i:
            return colour(shift(arg, i), b)
        return b, u-(u > i)
    return b, tuple(plug(c, arg, i+(len(u) == 1)) for c in u)


def contract(t, path):
    b, u = t
    if not path:
        (c, (body,)), arg = u
        return colour(plug(body, arg), b | c)
    i = path[0]
    return b, u[:i]+(contract(u[i], path[1:]),)+u[i+1:]


def step(t, path=()):
    counts["beta_steps"] += 1
    v = contract(t, path)
    need(erase(v) == one(erase(t), path), "label erasure")
    return v


def head(t, n, path=()):
    for _ in range(n):
        u = at(t, path)
        q = path
        while not p["redex"](erase(u)):
            need(isinstance(u[1], tuple) and len(u[1]) == 2, "stuck")
            u, q = u[1][0], q+(0,)
        t = step(t, q)
    return t


def clear(t):
    return int(not any(at(t, path)[0] for path, _ in walk(erase(t))))


def bitcost(t):
    need(erase(t) == O, "not an omega")
    return clear(t)


# Signed value for standard terms ending in the tagged seed with
# coloured second half. Count the first output separately if needed.
def score(t):
    first, z = t[1]
    if erase(first) == O:
        return bitcost(first) + score(z)
    if erase(first) == app(P, P):
        a, b = first[1]
        need(erase(z) == I and bitcost(at(b, (0, 0, 0))) == 0, "end")
        return bitcost(at(a, (0, 0, 0)))
    need(erase(first) == app(D, D, yes), "pending stop")
    a, b = first[1][0][1]
    pos = (0, 0, 0, 0)
    return bitcost(at(a, pos))-bitcost(at(b, pos))-score(z)


def turn(t, path):
    t = head(t, 3, path)
    return head(t, 2, path+(1,))


def test_colour():
    for path, _ in walk(O):
        v = paint(O, (path,))
        need(bitcost(step(v)) == 0, "lost omega colour")
    a = paint(P, ((0, 0, 0),))
    for u in (paint(P), a):
        t = apply(u, a, paint(I))
        need(score(head(t, 2)) == score(t), "base charge")
    v = apply(a, a, paint(I))
    for j in range(2):
        trial = app(D, D, yes, app(P, P, I))
        for path, _ in walk(trial):
            t = paint(trial, (path, (1, 0, 1, 0, 0, 0)))
            if j:
                t = apply(paint(D), paint(D), paint(yes), t)
            # One driver, then the E call inside the new driver.
            where = (1,)*j
            u = turn(turn(t, where), where+(1, 1))
            need(score(u) == score(t), "driver balance")
            counts["single_site_tests"] += 1
    for n in range(5):
        for bits in product(range(2), repeat=2*n):
            t = v
            for i, j in zip(bits[::2], bits[1::2]):
                halves = [paint(D, ((0, 0, 0, 0),) if b else ()) for b in (i, j)]
                t = apply(*halves, paint(yes), t)
            before = score(t)
            for k in reversed(range(n)):
                path = (1,)*k
                t = turn(turn(t, path), path+(1, 1))
            need(score(t) == before, "nested charge")
            need(score(apply(paint(O), t)) == before+1, "missing increment")
            counts["tower_checks"] += 1
    t = apply(labelled_identity, paint(O))
    need(bitcost(step(t)) == 0, "active identity")
    x = apply(paint(O), paint(I))
    # The two insertion points differ even after identity installation.
    need(bitcost(step(apply(labelled_identity, x))[1][0]) == 1, "whole")
    need(bitcost(step(apply(t, paint(I)), (0,))[1][0]) == 0, "operator")


if __name__ == "__main__":
    test_colour()
    print(json.dumps(dict(counts), sort_keys=True, indent=2))
