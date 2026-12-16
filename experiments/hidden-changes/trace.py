"""Finite checks for hidden-changes. Use two substitutions and tagged replay."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
probe = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, need, one, walk, redex, I, K, omega = (
    probe[k] for k in ("app", "lam", "need", "one", "walk", "redex", "I", "K", "omega"))
lift = probe["old"]["lift"]
B = lam(2, app(1, 0))
C = lam(2, 0)
T = lam(4, 3)
# Only the decoding step is exercised. No classifier computation is used.
Q = lam(1, I)
U = lam(1, app(0, B, Q, C, I, T))
M = lam(3, U)
proj = [lam(5, i) for i in reversed(range(5))]
tests = 0


def at(t, path):
    for i in path:
        t = t[i]
    return t


def spine(t, path=()):
    p = path
    t = at(t, p)
    while isinstance(t, tuple) and len(t) == 2 and not redex(t):
        p += (0,)
        t = t[0]
    need(redex(t), "no head step")
    return p


def advance(t, p):
    global tests
    tests += 1
    return one(t, p)


def heads(t, n, path=()):
    for _ in range(n):
        t = advance(t, spine(t, path))
    return t


def half(v):
    return lam(1, app(0, 0, app(0, C, M, lift(v, 1))))


def variations(n, fill):
    d = lam(2, app(1, *([fill]*(n-1)), 0))
    e = lam(n, n-1)
    need(heads(app(d, app(e, 1), 0), n+2) == app(1, 0), "open law")
    h = lam(1, app(d, 0, I))
    v = heads(h, 2, (0,))
    need(v == lam(1, app(0, *([fill]*(n-1)), I)), "arity")
    start = lam(1, app(lam(1, app(0, app(e, I),
                                    app(1, 1, app(1, C, M, app(I, 0))))), h))
    reduced = heads(start, n+6, (0,))
    # Remove the test classifier I and expose the head of its argument.
    path = (0, 1, 1)
    reduced = heads(reduced, 1, path)
    reduced = heads(reduced, 2, path+(0,))
    need(reduced == half(v), "translated half")
    u = app(reduced, reduced)
    need(heads(advance(u, ()), 8, (1,)) == app(u, U), "return")


def macro():
    def star(g, p, q):
        return app(g, proj[0], p, q)

    def call(*xs):
        t = xs[0]
        for x in xs[1:]:
            t = star(2, t, x)
        return t

    def field(i):
        return app(2, proj[i])

    h0 = lam(1, app(0, field(3)))
    j = call(field(1), field(3))
    m = call(field(4), 2)
    tail = call(1, field(2), m, call(j, 0))
    a = lam(1, star(1, lam(1, call(0, I, call(1, 1, tail))), h0))
    return app(lam(1, star(0, a, a)), U)


def decorate(t, label, path=()):
    if isinstance(t, int):
        return None
    return (label(path), tuple(decorate(u, label, path+(i,)) for i, u in enumerate(t)))


def nodes(d):
    if d is not None:
        yield d[0]
        for sub in d[1]:
            yield from nodes(sub)


def colored_call():
    start = macro()
    parent = {}
    ground = "ground"
    red = set()

    def find(p):
        while parent.setdefault(p, p) != p:
            p = parent[p]
        return p

    def link(p, q):
        parent[find(p)] = find(q)

    def copy(t, d, value, k=0):
        if isinstance(t, int):
            return value if t == k else None
        return d[0], tuple(copy(u, w, value, k+(len(t) == 1))
                           for u, w in zip(t, d[1], strict=True))

    def step(t, d, path):
        if not path:
            binder, argument = d[1]
            link(d[0], binder[0])
            return copy(t[0][0], binder[1][0], argument)
        i = path[0]
        children = list(d[1])
        children[i] = step(t[i], children[i], path[1:])
        return d[0], tuple(children)

    def reduce(t, d, path):
        return advance(t, path), step(t, d, path)

    def fold(t, d, prefix):
        t, d = reduce(t, d, prefix)
        for _ in range(500):
            for path, u in walk(at(t, prefix)):
                # Exactly the helper contractions. Keep the three main calls.
                if redex(u):
                    # Sites from B supply both main calls and two helpers.
                    node = d
                    for i in prefix+path:
                        node = node[1][i]
                    if node[0] == bsite and u[0] not in (T, Q):
                        continue
                    t, d = reduce(t, d, prefix+path)
                    break
            else:
                return t, d
        raise RuntimeError("macro bound")

    H0 = lam(1, app(0, I))
    H = lam(1, app(0, I, app(1, 1, app(1, C, M, app(I, 0)))))
    A = lam(1, app(H, H0))
    bsite, = (p+(0, 0) for p, u in walk(start) if u == B and p[:1] == (1,))
    left = decorate(start, lambda p: p)
    right = (ground, (decorate(lam(1, app(0, U)), lambda _: ground), left))
    target = app(A, A)
    x, xd = fold(start, left, ())
    y, yd = fold(app(lam(1, app(0, U)), start), right, (1,))
    need(x == target and y[1] == target, "macro result")
    for i in (0, 1):
        a = xd[1][i][1][0]
        red.add(a[1][1][1][0][0])
        red.add(a[1][0][1][0][1][0][1][1][0])
    for _ in range(5):
        x, xd = reduce(x, xd, spine(x))
    for _ in range(12):
        x, xd = reduce(x, xd, spine(x, (1,)))
    y, yd = reduce(y, yd, ())
    need(x == y == app(target, U), "colored target")
    for p, q in zip(nodes(xd), nodes(yd), strict=True):
        link(p, q)
    need(len(red) == 4 and len({find(p) for p in red}) == 1, "red alignment")
    need(find(next(iter(red))) != find(ground), "red survived")
    need(all(find(p) == find(ground) or p in red for p in nodes(xd)), "extra color")
    return dict(red=len(red), sites=len(set(nodes(left))),
                active=len({find(p) for p in nodes(xd)}))


def raised(d, n):
    return max(d[0], n), d[1]


def ranks(t):
    if isinstance(t, int):
        return 0, ()
    return 0, tuple(map(ranks, t))


def subst_rank(t, d, arg, n, k=0):
    if isinstance(t, int):
        return raised(arg, max(n, d[0])) if t == k else d
    return d[0], tuple(subst_rank(x, a, arg, n, k+(len(t) == 1))
                       for x, a in zip(t, d[1], strict=True))


def ranked_step(t, d, path):
    if not path:
        fn, arg = d[1]
        r = fn[0]
        w = subst_rank(t[0][0], fn[1][0], arg, r+1)
        return raised(w, max(d[0], r+1)), r, t[1], arg
    u, r, a, b = ranked_step(t[0], d[1][0], path[1:])
    return (d[0], (u, d[1][1])), r, a, b


def hidden(h, k):
    e = lam(2, app(1, 1, 0, 1))
    if h < 0:
        d = lam(1, app(e, e, app(0, 0)))
        start, slope = app(d, d), 1
    else:
        sel = lam(h+1, h)
        a = lam(1, app(e, e, app(0, sel, 0)))
        q = lam(1, app(0, a, *([omega]*h)))
        start, slope = app(q, sel, q), h+3
    t, d = start, ranks(start)
    first = []
    for j in range(6):
        hits, initial = 0, []
        for i in range(3*k+h+12):
            path = spine(t)
            d, r, v, arg = ranked_step(t, d, path)
            t = advance(t, path)
            if i < slope:
                initial.append(r)
            if i+1 == slope:
                need(t == app(e, e, start), "literal fixedness")
            if len(path)+1 == k and r >= k//2:
                hits += 1
                if hits == 2:
                    need(v == start, "hidden state")
                    t, d = v, arg
                    break
        else:
            raise RuntimeError("no jump found in bound")
        need(initial == list(range(j*slope, (j+1)*slope)), "rank sequence")
        first.append(initial[0])
    return first


def main():
    site_count = colored_call()
    calls = tests
    for n in range(1, 9):
        for t in (I, K, omega):
            variations(n, t)
    costs = tests-calls
    table = {str(k): [hidden(h, k) for h in range(-1, 5)] for k in (11, 18)}
    print(json.dumps(dict(sites=site_count, macro_steps=calls, copies=24,
                          variation_steps=costs, ranks=table,
                          rank_steps=tests-calls-costs), sort_keys=True))


if __name__ == "__main__":
    main()
