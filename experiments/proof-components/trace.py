"""Finite replay controls for components of a fixedness proof."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
base = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O, check, one, head, walk, redex = (
    base[k] for k in ("app", "lam", "I", "K", "omega", "need", "one", "head",
                      "walk", "redex"))
delta = (app(0, 0),)


# Index, (site,body) or (site,operator,argument)
def annotate(t, ids):
    return t if isinstance(t, int) else (next(ids), *(annotate(c, ids) for c in t))


def ground(t):
    return annotate(t, iter(lambda: 0, 1))


def erase(t):
    return t if isinstance(t, int) else tuple(erase(c) for c in t[1:])


def plug(t, a, k=0):
    # Weaken the argument by k as we cross the binders in the body.
    def shift(u, levels=0):
        if isinstance(u, int):
            return u + (k if u >= levels else 0)
        return (u[0], *(shift(c, levels + (len(u) == 2)) for c in u[1:]))

    if isinstance(t, int):
        return shift(a) if t == k else t - (t > k)
    return (t[0], *(plug(c, a, k + (len(t) == 2)) for c in t[1:]))


def reduce_at(t, p, edges):
    if not p:
        v, (w, b), a = t
        edges.append((v, w))
        return plug(b, a)
    i = p[0] + 1
    return t[:i] + (reduce_at(t[i], p[1:], edges),) + t[i+1:]


def encode(t, marked, label):
    if isinstance(t, int):
        return t
    children = tuple(encode(c, marked, label) for c in t[1:])
    if t[0] not in marked:
        return children
    if len(children) == 1:
        return (app(0, base["old"]["lift"](children, 1), label),)
    return app(children[0], K, children[1])


def proof(f, x, paths):
    numbers = iter(range(1, 100000))
    z = annotate(x, numbers)
    vertices = set(range(next(numbers)))
    edges, replay, out = [], [], []
    for t, steps in zip([z, (0, ground(f), z)], paths, strict=True):
        for p in steps:
            source = erase(t)
            p = next(q for q, v in walk(source) if redex(v)) if p is None else p
            u = reduce_at(t, p, edges)
            check(one(source, p) == erase(u), "origin substitution")
            replay.append((t, p, u))
            t = u
        out.append(t)

    def connect(a, b):
        if isinstance(a, int):
            check(a == b, "join index")
        else:
            edges.append((a[0], b[0]))
            for c, d in zip(a[1:], b[1:], strict=True):
                connect(c, d)

    connect(*out)
    groups = [{v} for v in sorted(vertices)]
    for a, b in edges:
        merged = set().union(*(g for g in groups if a in g or b in g))
        groups = [g for g in groups if g.isdisjoint(merged)] + [merged]
    cols = {v: min(g) for g in groups for v in g}
    free = [g for g in groups if 0 not in g]
    tests = 0
    for mask in product([0, 1], repeat=len(free)):
        active = set().union(*(g for g, bit in zip(free, mask) if bit))
        for label in (I, O):
            check(encode(out[0], active, label) == encode(out[1], active, label),
                  "translated join")
            for t, p, u in replay:
                a = encode(t, active, label)
                old, q = t, ()
                for i in p:
                    if old[0] not in active:
                        q += (i,)
                    elif len(old) == 2:
                        q += (0, 0, 1, 0)
                    else:
                        q += (0, 0) if i == 0 else (1,)
                    old = old[i+1]
                # (pair f label) K a -> K f label a ->* f a -> body[a].
                if old[0] in active:
                    for r in ((0,), (0, 0), (0,)):
                        a = one(a, q+r)
                a = one(a, q)
                check(a == encode(u, active, label), "translated contraction")
            tests += 1
    return z, cols, [len(vertices), len(edges), len(groups), tests]


def until_display(closure, cols, stop=None):
    t, env = closure
    stack, calls = [], []
    for k in range(1, 10001):
        if isinstance(t, int):
            t, env = env[t]
        elif len(t) == 3:
            stack.append((cols[t[0]], k, (t[2], env)))
            if stop is not None and t[0] in stop:
                return calls, stack[-1][2]
            t = t[1]
        else:
            if not stack:
                return calls, cols[t[0]]
            color, start, arg = stack.pop()
            calls.append((color, cols[t[0]], k-start+1))
            t, env = t[1], (arg,) + env
    raise AssertionError("UNKNOWN at machine cap")


def tests():
    rows = []
    d = (app(O, app(0, 0)),)
    z, cols, row = proof((app(O, 0),), app(d, d), [[()], [()]])
    rows.append(row)
    closure = (z, ())
    # Stop on entry to Omega, before evaluating it. Its divergence is separate.
    for j in range(128):
        calls, closure = until_display(closure, cols, (z[1][1][0], z[2][1][0]))
        c = cols[z[0]]
        check(c != 0 and cols[z[1][1][0]] == cols[z[2][1][0]] == 0, "self and permanent colors")
        check(calls == [(c, c, j+2)], "zero descent")

    costs = []
    for m in range(7):
        x = I
        for _ in range(m):
            x = app(I, x)
        z, cols, row = proof((I,), app(x, I), [[None]*(m+1), [()]])
        rows.append(row)
        calls, color = until_display((z, ()), cols)
        check(color == 0 and all(a == b != 0 for a, b, _ in calls), "constant")
        costs.append(calls[-1][2])
        check(costs[-1] == 3*m+2, "duration")

    z, cols, row = proof(I, app(delta, I), [[()], [(), ()]])
    rows.append(row)
    calls, _ = until_display((z, ()), cols)
    check(calls[0][0] == calls[0][1] and calls[1][0] != calls[1][1], "later mismatch")

    # Two copies of one binder. One fires, the other survives as the value.
    f, x = lam(2, app(1, 0)), (app(0, app(delta, I)),)
    z, cols, row = proof(f, x, [[None]*2, [None]*4])
    rows.append(row)
    c = cols[z[1][2][2][0]]
    check(c != 0 and cols[z[1][2][1][1][0]] == c, "active copied site")
    for label in (I, K, O, app(O, I)):
        t = encode(z, {i for i in cols if cols[i] == c}, label)
        # t I ->* pair I label. Applying second projection recovers label.
        check(head(app(t, I, lam(2, 0)), 10) == label, "recover edited label")

    # A redex under a binder with an open operand further weakened at a binder.
    z, cols, row = proof(I, (app(lam(2, 1), 0),), [[(0,)], [(), (0,)]])
    rows.append(row)
    return dict(graphs=rows, singleton=costs, zero=[128, 129],
                mismatch=[list(c) for c in calls], recovered=4)


if __name__ == "__main__":
    result = tests()
    check(result == json.loads((root/"results/proof-components/trace.json").read_text()),
          "output changed")
    print("PASS", result)
