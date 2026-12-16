"""Literal beta controls with the sample enumeration E(k) = pair(eta, k)."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
p = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, head, one, need, walk = (p[k] for k in ("app", "lam", "head", "one", "need", "walk"))
steps, lift, I, eta, omega = (p["old"][k] for k in ("steps", "lift", "I", "J", "omega"))


def pair(a, b):
    return lam(1, app(0, lift(a, 1), lift(b, 1)))


def num(k):
    u = 0
    for _ in range(k):
        u = app(1, u)
    return lam(2, u)


def succ(t):
    return lam(2, app(1, app(lift(t, 2), 1, 0)))


def gen(f):
    return app(f, f, f-1)


dummy = pair(eta, I)
f0 = lam(5, app(gen(4), 2, app(5, pair(eta, 2)),
                app(gen(4), succ(2), 1, app(3, 4, 3, succ(2)), 0)))
g0 = lam(3, app(gen(2), succ(0), app(3, dummy), app(1, 2, 1, succ(0)), app(1, 2, 1, 0)))


def j(i, x):
    f = app(lift(i, 1), f0, f0, g0)
    g = app(lift(i, 1), g0, f0, g0)
    return lam(1, app(f, num(0), app(0, pair(I, lift(x, 1))), app(g, num(0))))


l = lam(3, app(2, 2, 1, j(1, app(2, 2, 1, 0))))
h = app(l, l, I)


def r(t):
    return app(h, j(I, t))


def forest(k, x, tail=None):
    if tail is None:
        tail = app(g0, f0, g0, num(k))
    return app(f0, f0, g0, num(k), app(0, x), tail)


def activate(t, path, n, k):
    for _ in range(n):
        q, addr = t, path
        for i in path:
            q = q[i]
        while not p["redex"](q):
            q, addr = q[0], addr + (0,)
        t = one(t, addr)
    # Normalize new index fields, leaving all other positions alone.
    for addr, q in list(walk(t)):
        if q == succ(num(k)):
            where = addr + (0, 0, 1)
            t = one(one(t, where + (0,)), where)
    return t


def absorption():
    for k in range(5):
        e = pair(eta, num(k))
        a = activate(forest(k, dummy), (), 5, k)
        b = activate(forest(k, e), (1,), 3, k)
        need(a == b, "level link")
        for tail in (omega, 1):
            # Different dummy fields with the SAME arbitrary tail.
            a = activate(forest(k, dummy, tail), (), 5, k)
            b = activate(forest(k, pair(eta, num(k+1)), tail), (), 5, k)
            need(a != b, "premature identification")
            a = activate(a, (1, 0), 5, k+1)
            b = activate(b, (1, 0, 1), 3, k+1)
            need(a == b, "replacement above a foreign tail")
    return 15


def protected(u, depth=0):
    if isinstance(u, int):
        need(u != depth, "bare a")
        return 0
    if len(u) == 1:
        return protected(u[0], depth+1)
    if u[0] != depth:
        return protected(u[0], depth) + protected(u[1], depth)
    ((s, tag), x), = u[1]
    need(s == 0 and tag in (I, eta), "invalid pair")
    need(tag != I or x == depth+2, "lost the open input")
    return int(tag == I) + protected(x, depth+1)


def partial(depth):
    start = j(I, 0)[0]
    seen, layer, edges, copies = set(), {start}, 0, set()
    for n in range(depth+1):
        seen.update(layer)
        nxt = set()
        for t in layer:
            copies.add(protected(t))
            if n < depth:
                for addr, w in steps(t):
                    need(w == one(t, addr), "path mismatch")
                    edges += 1
                    nxt.add(w)
        layer = nxt - seen
    need(0 not in copies, "mark lost")
    return dict(depth=depth, nodes=len(seen), edges=edges, counts=sorted(copies))


def check_all():
    need(not list(steps(l)), "L must be normal")
    need(I != eta and not list(steps(eta)), "distinct normal tags")
    for u in (0, omega, app(omega, 1), j(I, 0)):
        need(head(app(h, u), 3) == r(app(h, u)), "H unfold")
        need(head(r(u), 3) == r(r(u)), "idempotence")
    e = lam(2, app(h, app(omega, app(1, 1, 0))))
    need(head(app(e, e, 0), 2) == app(h, app(omega, app(e, e, 0))), "escape")
    return dict(equations=9, links=absorption(), partial=partial(7))


if __name__ == "__main__":
    result = check_all()
    need(result == json.loads((root / "results/one-eta-class/trace.json").read_text()), "fixture")
    print("PASS", result)
