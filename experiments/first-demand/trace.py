"""First-demand controls on finite beta terms. Run with Python 3.12."""
from collections import Counter
import json
from pathlib import Path
import runpy

p = runpy.run_path(str(Path(__file__).resolve().parents[1]
                      / "regular-separation/probe.py"))
app, lam, I, one, need, redex, walk = (
    p[k] for k in ("app", "lam", "I", "one", "need", "redex", "walk"))
lift = p["old"]["lift"]
counts = Counter()


def normal(t):
    return not any(redex(a) for _, a in walk(t))


def check(t, result, key):
    need(normal(result), "target must be normal")
    for _ in range(1000):
        pos = next((pos for pos, a in walk(t) if redex(a)), None)
        if pos is None:
            need(t == result, "wrong normal form")
            counts[key + "_joins"] += 1
            return
        t = one(t, pos)
        counts[key + "_steps"] += 1
    raise RuntimeError("inconclusive at step cap")


def power(f, n, z):
    for _ in range(n):
        z = app(f, z)
    return z


def boxes(t, n=1):
    for _ in range(n):
        t = (app(0, lift(t, 1)),)
    return t


def mixed(j, x, y):
    if j == 0:
        return I
    return boxes(app(x, (app(lift(y, 1), (mixed(j-1, 1, 0),)),)))


def latency(depth):
    ops = [(I,)]
    for _ in range(depth+1):
        ops.append((boxes(app(0, ops[-1])),))
    for j in range(depth+1):
        f, v = ops[j+1], boxes(I, j+1)
        need(normal(f), "not normal")
        check(app(f, v), v, "fixed")
        for x, y in ((0, v), (v, 0)):
            check(mixed(j+1, x, y), boxes(app(0, ops[j])), "axes")
        for k in range(j+2):
            if k <= j:
                target = boxes(app(0, *reversed(ops[j-k:j+1])), k)
            else:
                target = boxes(I, j)
            check(app(power(f, k, 0), ops[j]), target, "delay")
            check(power(ops[j], k, app(0, ops[j])), target, "swapped")


def rotation(depth):
    # The finite identity control checks the stack algebra only.
    op, stack = I, []
    r = lam(2, app(0, I, 1))
    for m in range(1, depth+1):
        q = (op,)
        stack = [r, q, *stack]
        need(all(normal(d) for d in stack), "operand not normal")
        op = (boxes(app(0, r, q)),)
        target = app(0, *stack)
        check(power(op, m, 0), boxes(target, m), "rotation")
        for k in range(m+2):
            check(app(power(op, k, 0), *stack), target, "projection")


def weak(depth):
    d = (app(0, 0, 0),)
    t = app((I,), app(d, d))
    f = (boxes(app(0, t)),)
    check(t, I, "weak")
    u = t
    for k in range(1, depth+1):
        u = one(u, (1,) + (0,)*(k-1))
        counts["growth_steps"] += 1
        need(u == app((I,), app(d, *([d]*(k+1)))), "wrong divergent prefix")
        check(power(f, k, 0), boxes(app(0, I)), "weak_head")
        check(app(power(f, k, 0), t), app(0, I), "weak_return")


if __name__ == "__main__":
    bounds = dict(latency=8, rotation=5, weak=10)
    latency(bounds["latency"])
    rotation(bounds["rotation"])
    weak(bounds["weak"])
    print(json.dumps(dict(bounds=bounds, counts=counts), indent=2, sort_keys=True))
