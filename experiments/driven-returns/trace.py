"""Directed checks of the finite predecessor trees and the projection bound."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
p = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, need, one, walk, redex, I, bits, omega = (
    p[k] for k in ("app", "lam", "need", "one", "walk", "redex", "I", "bits", "omega"))
lift = p["old"]["lift"]


# A str is a variable, (binders, body, None) binds, embedded tuples are
# ordinary applications or lambdas. Already nameless subterms are closed.
def fn(vs, body):
    return vs, body, None


def compile_term(a, env=""):
    if isinstance(a, str):
        return env.index(a)
    if isinstance(a, int):
        return a
    if len(a) == 3:
        bs, t, _ = a
        return lam(len(bs), compile_term(t, bs[::-1]+env))
    return tuple(compile_term(u, env) for u in a)


zero = bits[0]
succ = compile_term(fn("nzs", app("s", "n")))
yes, no = bits
eq_half = compile_term(fn("dmn",
    app("m", app("n", yes, fn("p", no)),
        fn("r", app("n", no, fn("q", app("d", "d", "r", "q")))))))
eq = app(eq_half, eq_half)
W = compile_term(fn("wjsgp",
    app("p", fn("m", app(eq, "m", "j", "s", "g")),
        fn("z", app("z", app("w", "w", app(succ, "j"), "s", "g"))))))
stop = lam(2, omega)


def step(x):
    return fn("ab", app("b", x))


A = compile_term(fn("yc", app("y", app(W, W, zero, app("c", stop),
                                        app("c", step("y"))))))
target = lam(1, app(0, stop))


def start(m):
    u = zero
    for _ in range(m):
        u = lam(2, app(0, u))
    return compile_term(fn("c", app("c", fn("ab", app("a", u)))))


def next_digit(u):
    return compile_term(fn("c", app("c", step(u))))


def at(t, path):
    for i in path:
        t = t[i]
    return t


def peel(t, path):
    u = at(t, path)
    while isinstance(u, tuple) and len(u) == 2 and not redex(u):
        path, u = path + (0,), u[0]
    return one(t, path)


def tree(m):
    u = t = start(m)
    for _ in range(m+1):
        t = app(A, t)
    costs = []
    for i in range(m+1):
        path = (1,)*(m-i)
        need(at(t, path) == app(A, u), "missing actual inner call")
        u = next_digit(u) if i < m else target
        t = one(t, path)
        for n in range(1, 1000):
            t = peel(t, path + (0,))
            if at(t, path) == u:
                break
        else:
            raise RuntimeError("trace budget")
        costs.append(1+n)
    need(t == target, "terminal syntax")
    return costs

def pair(a, b):
    return lam(1, app(0, lift(a, 1), lift(b, 1)))


L, R = [lam(1, app(0, k)) for k in bits]
# P,D,T are free variables 0,1,2. Under the binder their indices shift.
G = lam(1, pair(app(2, app(L, 0)), app(3, app(L, 0), app(R, 0))))


def projections(n):
    v, t, u = app(R, 0), app(L, 0), 0
    for _ in range(n):
        u, v, t = app(G, u), app(2, t, v), app(1, t)
    q = app(R, u)
    counts = []
    for j in range(5):
        # Contract only sites present before this round. Keep L P and R P.
        sites = []
        for path, r in walk(q):
            if not redex(r):
                continue
            if j == 0:
                if r[0] != G:
                    continue
            elif r[0] in (L, R) and isinstance(r[1], int):
                continue
            sites.append(path)
        for path in sorted(sites, key=len, reverse=True):
            q = one(q, path)
        counts.append(len(sites))
    need(q == v, "projection expansion")
    return counts


def control():
    n = 0
    for b in (I, *bits, omega, target, app(A, omega)):
        t = lam(1, b)
        need(one(one(app(A, t), ()), (0,)) == t, "constant abstraction")
        n += 1
    return n


if __name__ == "__main__":
    trees = [tree(i) for i in range(9)]
    print(json.dumps({"terminal_depths": [0, 8], "contractions": [sum(t) for t in trees],
                      "constant_abstractions": control(),
                      "projection_rounds": [projections(i) for i in range(6)]},
                     sort_keys=True))
