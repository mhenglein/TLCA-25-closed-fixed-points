"""Literal reduction checks for the two menus. No assertion of inequivalence."""
from collections import Counter
from functools import cache
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
lib = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, one, need, redex, walk, I, K, omega = (
    lib[k] for k in ("app", "lam", "one", "need", "redex", "walk", "I", "K", "omega"))
counts = Counter()
zero = lam(2, 0)
names = ("f", "h", "g", "j", "n")


# Convert named templates to indices, allowing embedded closed terms.
def encode(t, env=()):
    if isinstance(t, int):
        return t
    if isinstance(t, str):
        return env.index(t)
    if len(t) == 3:
        args, body, _ = t
        return lam(len(args), encode(body, tuple(reversed(args)) + env))
    return tuple(encode(c, env) for c in t)


def bind(args, body):
    return args, body, None


def layer(x):
    return app("f", *names, "a", zero, app("a", x),
               app("g", *names, "a", zero))


def launch(kind):
    more = ("v",) if kind else ()
    call = app("v" if kind else "n", "t", *more, *names, K if kind else I)
    return encode(bind(("t", *more, *names, "z", "a"), layer(call)))


N, R = map(launch, range(2))
half = lam(2, app(0, app(1, 1, 0)))


def menu(i, end):
    # Fixed finite examples. The even tags differ and both guards are normal
    # with free k. The odd guard reconstructs Turing's program.
    if i == 0:
        return app("n", app("k", I, I, K if end else I), *names, I)
    return app("k", I, I, half, half, bind(("x", "a"), layer("x")))


def gen(i, end):
    def f(r, k, y, z):
        return app(names[r], *names, "a", k, y, z)

    def g(r, k):
        return app(names[r+2], *names, "a", k)

    s = bind(("u", "v"), app("u", app("k", "u", "v")))
    print_arg = app("a", menu(i, end))
    child = f(1-i, s, print_arg if end else "y", g(1-i, s))
    body = app(child, g(i, "k")) if end else f(i, "k", print_arg, app(child, "z"))
    args = (*names, "a", "k") + (() if end else ("y", "z"))
    return encode(bind(args, body))


d = (*(gen(i, j) for j in range(2) for i in range(2)), N)
atoms = (*d, R, I, K)
# Literal C(d*) with x,a bound.
F = lam(2, app(d[0], *d, 0, zero, app(0, 1), app(d[2], *d, 0, zero)))


@cache
def weight(t):
    if isinstance(t, int) or t in atoms:
        return 1
    return 1 + sum(weight(c) for c in t)


def fire(t, pos=()):
    counts["contractions checked both ways"] += 1
    return one(t, pos)


def head(t):
    r, p = t, ()
    while not redex(r):
        need(isinstance(r, tuple) and len(r) == 2, "head blocked")
        r, p = r[0], p + (0,)
    return fire(t, p)


def steps(t, n):
    for _ in range(n):
        t = head(t)
    return t


def calls():
    for atom in atoms:
        need(not any(redex(x) for _, x in walk(atom)), "atom not normal")
    for kind, tag in product(range(2), (I, K, omega, app(I, K))):
        start = app(R, tag, R, *d, K) if kind else app(N, tag, *d, I)
        t = head(start)
        for pending in reversed(range(1, 7+kind)):
            p = (0,) * pending
            op = t
            for _ in range(pending):
                op = op[0]
            need(op not in atoms, "compressed head")
            # Also take every possible single internal contraction.
            for path, x in walk(op):
                if redex(x):
                    other = fire(t, p + path)
                    need(weight(head(other)) < weight(other), "internal failure")
                    counts["internal variants"] += 1
            u = head(t)
            need(weight(u) < weight(t), "failed to shrink")
            t = u
            counts["pending stops"] += 1
        need(t == head(app(F, start)), "wrong recursive call")
        counts["literal returns"] += 1


def blocks(i, k):
    a, z = 0, 1  # Two different free names.
    s = lam(2, app(1, app(k, 1, 0)))

    def g(j, q):
        return app(d[j+2], *d, a, q)

    def h(j, q, y, u):
        return app(d[j], *d, a, q, app(a, y), u)

    def child(payload):
        return h(1-i, s, payload, g(1-i, s))

    P, Q = ((app(k, I, I, half, half, F),) * 2 if i
            else tuple(app(N, app(k, I, I, tag), *d, I) for tag in (I, K)))
    T = g(i, k)
    tail = app(child(Q), T)
    target = h(i, k, P, tail)
    need(steps(h(i, k, Q, T), 9) == target, "front")
    need(steps(T, 7) == tail, "tail")
    need(steps(h(i, k, P, T), 8)[1] == T, "lost tail at pending stop")
    need(steps(h(i, k, Q, z), 9) == h(i, k, P, app(child(Q), z)), "fresh end")
    counts["pairs of expansions"] += 1
    if i:
        need(steps(P, 7) == head(app(F, app(half, half, F))), "odd choice")


if __name__ == "__main__":
    calls()
    blocks(0, zero)
    blocks(1, lam(2, app(1, 0)))
    print(json.dumps(counts, sort_keys=True, indent=2))
