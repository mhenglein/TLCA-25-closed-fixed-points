"""History example. Every de Bruijn contraction also checked with fresh names."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
probe = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, need, one, redex, I, K, omega = (
    probe[k] for k in ("app", "lam", "need", "one", "redex", "I", "K", "omega"))
lift = probe["old"]["lift"]
steps = 0


def pack(*xs):
    return (app(0, *(lift(x, 1) for x in xs)),)


def get(x, n, i):
    return app(x, lam(n, n-1-i))


def slot(n, i):
    return (0,) + (0,)*(n-1-i) + (1,)


def operator(f, m):
    p = get(0, 2, 0)
    x = [get(p, m, i) for i in range(m)]
    return (pack(pack(*x[1:], app(lift(f, 1), x[0])),
                 pack(x[0], get(0, 2, 1))),)


def fire(t, p):
    global steps
    steps += 1
    return one(t, p)


def reduce_at(t, p, count):
    for _ in range(count):
        v = t
        for i in p:
            v = v[i]
        q = p
        while not redex(v):
            need(isinstance(v, tuple) and len(v) == 2, "head step unavailable")
            v, q = v[0], q + (0,)
        t = fire(t, q)
    return t


def law(m):
    # f and z are free, no promise on z
    t = z = 1
    f = 0
    for _ in range(m):
        t = app(operator(f, m), t)
    read = lambda x: get(get(x, 2, 0), m, 0)
    t = reduce_at(read(t), (), m*(1+3+1+m))
    need(t == app(f, read(z)), "open reader law")


def state(v, h):
    return pack(pack(*v), h)


def prepend(v, tail):
    for x in v:
        tail = pack(x, tail)
    return tail


def half(v):
    # All x in v are closed
    return (prepend(v, app(0, 0)),)


def tick(t, m):
    t = fire(app(operator(I, m), t), ())
    for i in range(m):
        t = reduce_at(t, slot(2, 0)+slot(m, i), 3+1+m+(i == m-1))
    t = reduce_at(t, slot(2, 1)+slot(2, 0), 3+1+m)
    return reduce_at(t, slot(2, 1)+slot(2, 1), 3)


def orbit(v, d):
    m = len(v)
    block = v[:d]
    hist = app(half(block), half(block))
    y = t = state(v, hist)
    for i in range(d):
        t = tick(t, m)
        w = v[i+1:] + v[:i+1]
        need(t == state(w, prepend(v[:i+1], hist)), "update")
        if i+1 < d:
            j = next(j for j in range(m) if w[j] != v[j])
            q = get(get(t, 2, 0), m, j)
            need(reduce_at(q, (), 3+1+m) == w[j], "earlier differing projection")
    need(t == fire(y, slot(2, 1)), "whole-state join")


def colors(a, b):
    x, y = half([a]), half([b])
    tail = app(y, y)
    need(fire(app(x, y), ()) == pack(a, tail), "initial digit")
    need(fire(tail, ()) == pack(b, tail), "constant suffix")


def main():
    need(fire(omega, ()) == omega, "divergent control")
    for a in (K, omega):
        for b in (K, omega):
            colors(a, b)
    counts = []
    for m in range(1, 6):
        n = steps
        law(m)
        orbit([omega]+[K]*(m-1), m)
        if m == 4:
            orbit([K, omega]*2, 2)
        counts.append(steps-n)
    print(json.dumps(dict(steps=steps, by_length=counts, color_pairs=4,
                          laws=5, periods=[1, 2, 3, 4, 2, 5]), sort_keys=True))


if __name__ == "__main__":
    main()
