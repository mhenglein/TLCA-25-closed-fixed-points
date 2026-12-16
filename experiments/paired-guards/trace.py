"""Exact short packet reductions and arity-two pop controls."""
from collections import Counter
import json
from pathlib import Path
import runpy

prev = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                          "fixed-portfolios/trace.py"))
app, lam, one, need, redex, walk, I, K, omega, bind, encode, pack = (
    prev[k] for k in ("app", "lam", "one", "need", "redex", "walk", "I", "K",
                      "omega", "bind", "encode", "pack"))
counts = Counter()


def fire(t, path=()):
    counts["beta"] += 1
    return one(t, path)


def at(t, p):
    for i in p:
        t = t[i]
    return t


def head(t, p=()):
    r = at(t, p)
    while not redex(r):
        need(isinstance(r, tuple) and len(r) == 2, "head redex missing")
        p, r = p+(0,), r[0]
    return fire(t, p)


def steps(t, n, p=()):
    for _ in range(n):
        t = head(t, p)
    return t


# Expanded front with one arbitrary side slot. All f,g instances have the
# observation variable c as their sole free variable (de Bruijn index 0).
f, g, k, inc = (prev[b] for b in ("f", "g", "index", "succ"))
nextk = app(inc, k)
guards = [app(omega, lam(1, app(0, 0))), app(omega, lam(1, app(0, app(0, 0))))]
projections = [K, lam(2, 0)]


def row(i, old, extra):
    tail = app(f, nextk, app("c", old), app(g, nextk), app(g, k))
    side = bind(("u",), app("u", extra))
    return app(guards[i], bind(("c",), app(f, k, app("c", side), tail)))


def call(i, v="v", r="r"):
    return app(v, v, projections[i], r)


def body(i):
    x = row(i, call(i), app(call(1-i), I))
    return bind(("r", "h"), app("h", x))


V = encode(bind(("v", "s"), app("s", body(0), body(1))))
oldpos = (1, 0, 1, 0, 0, 1, 1)


def packets():
    for t in (I, K, omega):
        tag = lam(1, app(0, t, 0))
        for i in (0, 1):
            x = call(i, V, tag)
            side = app(call(1-i, V, tag), I)
            r = encode(row(i, x, side))
            need(at(r, oldpos) == x, "old pack site")
            u = x
            for _ in range(5):
                need(len(u) == 2 and u[1] == tag, "early tag loss")
                counts["pending"] += 1
                u = head(u)
            need(u == pack(r), "exposed body")
            # At the selected wrapper K must agree with [K I].
            altered = encode(row(i, pack(app(x, I)), side))
            right = steps(altered, 7, oldpos+(0, 1))
            left = steps(r, 5, oldpos)
            need(left == right, "pack fixedness")
            counts["packet joins"] += 1


# The first n+1 heads of T_n(v) form n copies of v0 followed by v.
v0, v1, v2 = (lam(3, i) for i in range(3))
grow = lam(2, app(0, v0, 1))
star = app(prev["theta"], grow)


def init(v, eta):
    t = lam(1, app(0, v, star))
    letter = lam(1, app(4, 0)) if eta else 3
    d = lam(3, app(letter, app(2, 2, app(grow, 1), I)))
    return app(d, d, t, I)


def fields(t, n):
    result = []
    for _ in range(n):
        for _ in range(10):
            if len(t) == 1:
                break
            t = head(t)
        need(len(t) == 1, "state unexposed")
        left = steps(app(t, K), 3)
        need(left in (v0, v1, v2), "unknown selector")
        result.append(left)
        t = steps(app(t, projections[1]), 3)
    return tuple(result)


def history(t, shift, v):
    for n in range(-shift, 9):
        arity_two = []
        for _ in range(20):
            u, m = t, 0
            while isinstance(u, tuple) and len(u) == 2:
                m += 1
                operand = u[1]
                u = u[0]
            if u == 0:
                need(m == 1, "output")
                t = operand
                break
            if m == 2:
                arity_two.append(fields(operand, n+1))
            t = head(t)
        else:
            raise AssertionError("fuel")
        want = [(v0,)*n + (v,)] if n >= 0 else []
        need(arity_two == want, "wrong operand sequence")
        counts["layers"] += 1


def streams():
    for v in (v0, v1, v2):
        for eta in (False, True):
            q = init(v, eta)
            history(q, 0, v)
            # All one-step choices before removing the state binder.
            for pos, u in walk(q):
                if redex(u):
                    history(fire(q, pos), 0, v)
                    counts["single steps"] += 1
            for shift in (1, 2, 3):
                q = app(0, q)
                history(q, shift, v)
            # Two head steps intentionally delete the first arity-two pop.
            u = steps(init(v, eta), 2)
            for _ in range(1+int(eta)):
                u = head(u)
            need(u[0] == 0, "deleted pop")
            need(fields(u[1][0][1], 2) == (v0, v), "next state")
            counts["deleted first pops"] += 1


if __name__ == "__main__":
    packets()
    streams()
    print(json.dumps(counts, sort_keys=True, indent=2))
