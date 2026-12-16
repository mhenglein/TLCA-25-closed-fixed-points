"""Bounded beta replays and position checks for exit-programs.md."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
p = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, need, one, head, I, omega = (
    p[k] for k in ("app", "lam", "need", "one", "head", "I", "omega"))
lift = p["old"]["lift"]
# x is 0. A literal f uses 1. Temporarily use 2,3 for different sources.
F = ("f", None)
weight = {"f": 1, "P": -1, "E": 0}


def pair(c, u):
    return lam(1, app(0, c, lift(u, 1)))


def driver(kind, c, color):
    k = color + 2
    if kind == "D":
        d = lam(2, app(k, app(1, 1, pair(c, 0))))
    else:
        need(kind == "E", "driver")
        d = lam(2, pair(c, app(1, 1, app(k, 0))))
    return app(d, d)


def term(w, x=0, red=1, blue=1):
    for op, c in reversed(w):
        if op == "f":
            x = app(1, x)
        elif op == "P":
            x = pair(c, x)
        else:
            x = app(driver(op, c, red if op == "D" else blue), x)
    return x


def read(w, N):
    length, guards = 0, []
    for op, _ in w:
        length += weight.get(op, N)
        if op == "f":
            guards.append(length)
    need(guards == sorted(set(guards)), "guard order")
    need(all(1 <= k <= length for k in guards) and length >= 0, "range")
    return length, guards


def advance(w, i):
    op, c = w[i]
    P = ("P", c)
    mid = [F, w[i], P] if op == "D" else [P, w[i], F]
    v = w[:i] + mid + w[i+1:]
    path = sum(((0, 1) if k == "P" else (1,) for k, _ in w[:i]), ())
    need(one(one(term(w), path+(0,)), path) == term(v), "driver unfolding")
    for N in (10, 11):
        l, a = read(w, N)
        m, b = read(v, N)
        b.pop(w[:i].count(F))
        need((l, a) == (m, b), "displaced guard")


def examples():
    words = advances = 0
    for r in range(3):
        for tags in product((I, omega), repeat=r):
            for bits in product(range(2), repeat=2*r+1):
                w = [F]*bits[0]
                for j, c in enumerate(tags):
                    w += [("D", c)] + [("P", c)]*bits[2*j+1]
                    w += [("E", c)] + [F]*bits[2*j+2]
                for N in (10, 11):
                    need(read(w, N)[0] == r*N + sum(bits[::2]) - sum(bits[1::2]), "sum")
                for i, (op, _) in enumerate(w):
                    if op in ("D", "E"):
                        advance(w, i)
                        advances += 1
                words += 1
    return {"words": words, "advances": advances, "N": [10, 11]}


def colors():
    n = 0
    for c in (I, omega):
        for j in range(5):
            w = [("D", c)] + [("P", c)]*j + [("E", c)]
            u = [("D", c), ("P", c)] + w[1:]
            t = term(w, red=2, blue=3)
            need(head(t, 2) == app(2, term(u, red=2, blue=3)), "red first")
            path = (1,) + (0, 1)*j
            need(one(one(t, path+(0,)), path) ==
                 term(u, app(3, 0), red=2, blue=3), "blue last")
            n += 1
    return n


def queues():
    L = lam(1, app(I, app(2, app(I, 0))))
    t = app(L, 0)
    need(one(head(t, 1), (1, 1)) == app(I, app(1, 0)), "produce")
    need(head(t, 2) == app(1, app(I, 0)), "consume")
    for n in range(1, 13):
        # Raise the f layers under the binder, leaving its parameter at 0.
        R = lam(1, lift(term([F]*(n-1)), 1, 1))
        L = lam(1, app(lift(R, 1), app(2, 0)))
        t = app(L, 0)
        need(head(t, 1) == app(R, app(1, 0)), "literal producer")
        need(head(t, 2) == one(app(1, app(R, 0)), (1,)) ==
             term([F]*n), "conversion control")
    return {"sharp_queue": 1, "conversion_only": [1, 12]}


if __name__ == "__main__":
    print(json.dumps({**examples(), "colored_pairs": colors(), **queues()},
                     indent=2, sort_keys=True))
