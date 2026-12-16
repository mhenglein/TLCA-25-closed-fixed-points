"""Finite controls on rank truncation and periodic erasure. No random input."""
import json
import runpy
from itertools import product
from pathlib import Path

root = Path(__file__).resolve().parents[2]
probe = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, need, one, walk, redex, I, K, omega = (
    probe[k] for k in ("app", "lam", "need", "one", "walk", "redex", "I", "K", "omega"))
lift = probe["old"]["lift"]
steps = 0


def at(t, p):
    for i in p:
        t = t[i]
    return t


def step(t, p):
    global steps
    steps += 1
    return one(t, p)


def heads(t, n, path=()):
    for _ in range(n):
        p = path
        while not redex(at(t, p)):
            need(isinstance(at(t, p), tuple) and len(at(t, p)) == 2, "no head")
            p += (0,)
        t = step(t, p)
    return t


E = lam(2, app(1, 1, 0, 1))


def layer(t):
    return app(E, E, t)


D = lam(2, layer(app(1, 1, 0)))
bits = lam(1, I), omega
V = lam(2, app(1, 2))
F = lam(2, layer(app(1, lam(2, app(0, 2)))))


def test(t):
    return app(D, D, t)


def block(w, t):
    for b in reversed(w):
        t = lam(1, app(0, bits[b], lift(t, 1)))
    return t


def stream(w):
    h = lam(1, block(w, app(0, 0)))
    return app(h, h)


def period(w):
    h = stream(w)
    need(heads(h, 1) == block(w, h), "unroll")
    for i, b in enumerate(w):
        v = block(w[i:], h)
        next_v = block(w[i+1:], h)
        x = lam(1, test(app(v, 0)))
        y = lam(1, test(app(next_v, 0)))
        u = heads(app(F, x), 1)
        # Inside the lambda and the rigid layer, then in T's last argument.
        u = heads(u, 1, (0, 1))
        u = heads(u, 3, (0, 1, 1))
        need(u == heads(y, 2, (0,)), "shift")
        r = heads(app(x, V), 1)
        r = heads(r, 3+(1-b), (1,))
        need(r == test(app(omega, 0) if b else I), "read")
        need(heads(r, 2) == layer(r), "T unfold")
        need(heads(layer(r), 2) == app(layer(r), E), "append")


# Coordinates paired with each de Bruijn term. None represents a cut root.
def labels(t, seed, k=1):
    return ((seed*k) % 4, () if isinstance(t, int) else
            tuple(labels(x, seed, 3*k+i+1) for i, x in enumerate(t)))


def raise_to(d, n):
    if d is None:
        return None
    return max(d[0], n), d[1]


def fill(t, d, v, r, i=0):
    if d is None:
        return None
    if isinstance(t, int):
        return raise_to(v, max(d[0], r)) if t == i else d
    return d[0], tuple(fill(x, u, v, r, i+(len(t) == 1))
                       for x, u in zip(t, d[1], strict=True))


def move(t, d, p):
    if d is None:
        return None
    if not p:
        l, r = d[1]
        if l is None:
            return None
        k = l[0]+1
        return raise_to(fill(t[0][0], l[1][0], r, k), max(k, d[0]))
    i = p[0]
    z = list(d[1])
    z[i] = move(t[i], z[i], p[1:])
    return d[0], tuple(z)


def cut(d, b):
    if d is None or d[0] >= b:
        return None
    return d[0], tuple(cut(c, b) for c in d[1])


def masks(t, d, p):
    global comparisons
    v = move(t, d, p)
    for b in range(1, 6):
        need(cut(v, b) == cut(move(t, cut(d, b), p), b), "pruning")
        comparisons += 1
    return step(t, p), v


comparisons = 0


def peak(m, n, seed):
    # Compute all nested single peaks, always contracting the root.
    global peaks
    t = app(lam(1, m), n)
    d = labels(t, seed)
    u, a = masks(t, d, ())
    for p, r in walk(t):
        if not p or not redex(r):
            continue
        v, e = masks(t, d, p)
        v, e = masks(v, e, ())
        w, f = u, a
        if p[0] == 0:
            paths = [p[2:]]
        else:
            paths = [j+p[1:] for j, z in walk(m)
                     if isinstance(z, int)
                     and z == sum(len(at(m, j[:k])) == 1 for k in range(len(j)))]
        for path in paths:
            w, f = masks(w, f, path)
        need(v == w and e == f, "residuals")
        peaks += 1


peaks = 0


def corridors():
    # Literal closed spine and a chain of closed gates with open bodies.
    h = lam(1, app(I, app(0, 0)))
    q = lam(2, app(lam(1, app(2, 2, 0)), 0))
    t = app(h, h)
    w = lam(1, app(q, q, 0))
    d, e = labels(t, 0), labels(w, 0)
    p, s = (), (0,)
    for k in range(24):
        t, d = masks(t, d, p)
        w, e = masks(w, e, s+(0,))
        w, e = masks(w, e, s)
        z, v = d, e[1][0]
        for i in range(k+1):
            need(z[0] == i+1 and v[0] >= i+1, "root dates")
            need(v[1][0][0] == 0, "low closed gate")
            z, v = z[1][1], v[1][0][1][0]
        p += (1,)
        s += (0, 0)
    return k+1


def main():
    need(heads(app(K, I), 1) == bits[0], "normalize")
    periods = 0
    phases = 0
    for n in range(1, 6):
        for w in product(range(2), repeat=n):
            period(w)
            periods += 1
            phases += n
    first = steps
    for m, n, seed in product(
            (0, 1, app(0, 0), app(I, 0), lam(1, app(1, app(I, 1))),
             app(K, app(I, 0), 1), omega),
            (I, omega, app(I, 1), lam(1, app(I, app(I, 0)))), range(4)):
        peak(m, n, seed)
    depth = corridors()
    print(json.dumps(dict(periods=periods, phases=phases, period_steps=first,
                          peaks=peaks, rank_steps=steps-first, truncations=comparisons,
                          depth=depth), sort_keys=True))


if __name__ == "__main__":
    main()
