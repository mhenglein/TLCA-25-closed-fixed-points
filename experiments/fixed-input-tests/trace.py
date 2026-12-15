"""Finite checks of phase cuts. Python 3.12. No unbounded reductions."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
ops = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O = (ops[n] for n in ("app", "lam", "I", "K", "omega"))
one, walk, redex, need = (ops[n] for n in ("one", "walk", "redex", "need"))
pair = lam(2, app(0, 1, (app(0, 2),)))


def guard(t, d=0):
    if isinstance(t, int):
        need(t < d, "open operator")
        return t
    if len(t) == 1:
        return (guard(t[0], d + 1),)
    return app(d + 1, guard(t[0], d), guard(t[1], d))


def clock(h, n, tag):
    q = lam(n + 4, I)
    v = lam(2, app(0, (app(1, guard(h), app(2, 2)),), tag))
    j = (app(0, q, *([I] * n), v, 0, I),)
    return app(j, j)


def last(h, x, tag):
    return app((app(0, (app(1, guard(h), x),), tag),), I)


def states(h, n, tag):
    start = clock(h, n, tag)
    t = start
    path = []
    for _ in range(2*n + 8):
        ps = [p for p, v in walk(t) if redex(v)]
        need(len(t) == 2 and len(ps) == 1, "phase")
        path.append(t)
        t = one(t, ps[0])
    need(t == last(h, start, tag), "last expansion")
    return path


def restore(t, h):
    if isinstance(h, int):
        need(t == h, "variable")
        return []
    if len(h) == 1:
        return [(0,) + p for p in restore(t[0], h[0])]
    need(t[0][0] == I, "missing guard")
    return [(0,)] + [(i,) + p for i, x in enumerate((t[0][1], t[1]))
                    for p in restore(x, h[i])]


def decode(h, x):
    t = last(h, x, K)
    for p in [(), (0,), (), (0,)]:
        t = one(t, p)
    need(t[1] == x, "input changed")
    ps = restore(t[0], h)
    for p in ps:
        t = one(t, (0,) + p)
    need(t == app(h, x), "decode")
    return 4 + len(ps)


def primary():
    out = []
    for h in [I, O, (I,), pair]:
        groups = [states(h, n, K) for n in range(5)]
        sites = 0
        for i, group in enumerate(groups):
            other = {s for j, g in enumerate(groups) if i != j for s in g}
            for s in group:
                need(not any(t in other for _, t in walk(s)), "phase overlap")
                sites += 1
        counts = []
        for x in [O, app(O, I), app(I, O)]:
            for _ in range(3):
                counts.append(decode(h, x))
                x = app(h, x)
        out.append([sites, sum(counts)])
    need(sum(redex(t) for _, t in walk(clock(I, 0, O))) > 1, "bad tag")
    return out


def replace(t, path, v):
    if not path:
        return v
    i = path[0]
    return t[:i] + (replace(t[i], path[1:], v),) + t[i+1:]


def copying():
    # Duplicate one phase, then advance its copies independently.
    read_right = lam(2, 0)
    calls = states(pair, 0, K)
    n = 0
    for a in range(len(calls)):
        for b in range(len(calls)):
            t = one(app(pair, calls[0]), ())
            left, right = (0, 0, 1), (0, 1, 0, 1)
            for pos, limit in [(left, a), (right, b)]:
                for j in range(limit):
                    p = next(p for p, v in walk(calls[j]) if redex(v))
                    t = one(t, pos + p)
            need(t == (app(0, calls[a], (app(0, calls[b]),)),), "phase copies")
            # Open inputs 1 and 0 lifted through one and two binders.
            v = replace(replace(t, left, 2), right, 2)
            r = app(v, read_right, I)
            for p in [(0,), (0, 0), (0,), (), ()]:
                r = one(r, p)
            need(r == 0, "right projection")
            n += 1
    return n


if __name__ == "__main__":
    result = {"phases": primary(), "cuts": copying()}
    print(json.dumps(result, sort_keys=True))
    path = root / "results/fixed-input-tests/trace.json"
    need(json.loads(path.read_text()) == result, "stored results differ")
