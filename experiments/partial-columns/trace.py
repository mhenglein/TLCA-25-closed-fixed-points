"""Finite checks for partial columns. No random input or external packages."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
payloads = runpy.run_path(str(root / "experiments/open-payloads/trace.py"))
app, lam, need, one, lift, redex, abstract, I, K, omega = (
    payloads[k] for k in ("app", "lam", "need", "one", "lift", "redex",
                          "abstract", "I", "K", "omega"))
steps = 0


def at(t, path):
    for i in path:
        t = t[i]
    return t


def heads(t, n, pos=()):
    global steps
    for _ in range(n):
        p = pos
        v = at(t, p)
        while not redex(v):
            need(isinstance(v, tuple) and len(v) == 2, "no head step")
            v = v[0]
            p += (0,)
        t = one(t, p)
        steps += 1
    return t


def box(v):
    return lam(1, app(0, lift(v, 1)))


def inner(t):
    # Literal forest with a test list. Only its outer abstraction matters.
    return abstract(lam(2, app(0, lift(t, 2))))


F = lam(1, box(inner(0)))
b = lam(2, box(app(1, 0)))
c = lam(2, inner(app(1, 0)))
# Payload path in the literal forest after removing the B tag.
site = (0, 0, 1, 1, 0, 0, 1)


def probe(g, t):
    D = lam(3, app(0, inner(box(app(2, 2, app(g, 1), I)))))
    v = app(D, D, t, I)
    for i in range(4):
        need(len(v) == 2, "pending")
        u = app(lift(v[0], 1), 0)
        w = heads(u, 3-i if i < 3 else 1)
        if i < 3:
            # Two contractions feed d,t and a third the fresh variable.
            need(w[0] == 0 and len(w) == 2, "one operand")
        else:
            need(w == 0, "none")
        v = heads(v, 1)
    inner_call = box(app(D, D, app(g, t), I))
    need(v == inner(inner_call), "exit")
    need(at(v, site) == lift(inner_call, 3), "payload")
    need(heads(app(F, inner_call), 1) == box(v), "unfold")


def printed(k, e, s):
    # Update (x1,...,xk) to (x2,...,xk,Omega x1).
    op = app(k, k, *reversed(range(k-1)))
    state = app(omega, k-1)
    u = app(b, op, state)
    for _ in range(e-1):
        u = app(F, u)
    h = lam(k, app(c, lam(1, u)))
    xs = [I, K, omega, 0, s][:k-1] + [s]
    l = app(h, h, *xs[:-1])
    v = heads(app(b, l, s), 2)
    need(v == box(app(l, s)), "outer")
    op = l
    for i in range(k+1):
        w = heads(app(lift(op, 1), 0), k+2-i)
        need(len(w) == 1, "binder at fresh input")
        op = heads(op, 1)
    j = heads(app(op, s), 1)
    r = heads(j, 1, site)
    v = app(b, app(h, h, *xs[1:]), app(omega, xs[0]))
    for _ in range(e-1):
        v = app(F, v)
    need(r == inner(v), "ordinary successor")


def finite(s, t):
    # Three name payloads and one beta variant per name.
    # Each has a B tag. Only the six inputs have a represented B tag.
    colors = list(range(12))

    def link(i, j):
        x, y = colors[i], colors[j]
        for k, v in enumerate(colors):
            if v == y:
                colors[k] = x

    for i in range(3):
        link(i, 3+i)
        link(6+i, s[i])
        link(9+i, s[t[i]])
    while True:
        old = colors[:]
        for i, j in product(range(6), repeat=2):
            if colors[i] == colors[j]:
                link(6+i, 6+j)
        if old == colors:
            break
    # Independent test by all equivalences closed under the action
    # and containing just the single-step discrepancies.
    kernels = [v for v in product(range(3), repeat=3)
               if all(v[s[i]] == v[s[t[i]]] for i in range(3))
               and all(v[i] != v[j] or v[s[i]] == v[s[j]]
                       for i, j in product(range(3), repeat=2))]
    for i, j in product(range(3), repeat=2):
        need((colors[i] == colors[j]) == all(v[i] == v[j] for v in kernels),
             "kernel mismatch")
    return len({colors[i] for i in range(3) if colors[i] == colors[s[i]]})


def main():
    for g, v in product((I, K, omega, lam(1, app(0, 0))), (I, K, 0, omega)):
        probe(g, v)
    before = steps
    for k, e, t in product(range(1, 6), (1, 2, 5), (0, omega, K)):
        printed(k, e, t)
    counts = [0]*4
    for s, t in product(product(range(3), repeat=3), repeat=2):
        counts[finite(s, t)] += 1
    print(json.dumps(dict(probes=16, drivers=45, probe_steps=before,
                          driver_steps=steps-before, fixed_counts=counts), sort_keys=True))


if __name__ == "__main__":
    main()
