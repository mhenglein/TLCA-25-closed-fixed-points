"""Finite checks of the ordered arguments and the head-visit pruning."""
from itertools import permutations
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
probe = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, need, one, walk, redex, I, omega = (
    probe[k] for k in ("app", "lam", "need", "one", "walk", "redex", "I", "omega"))


def half(p):
    r = len(p)
    t = app(r, r, *reversed(range(r)))
    for i in reversed(p):
        t = app(r - 1 - i, t)
    return lam(1 + r, app(t, omega))


def machine(t, steps):
    # Unshared closures, with the absolute position in the initial spelling.
    path, env, stack = (), (), []
    visits, trace = set(), []
    for _ in range(steps):
        visits.add(path)
        if isinstance(t, int):
            trace.append("lookup")
            t, path, env = env[t]
        elif len(t) == 2:
            trace.append("push")
            stack.append((t[1], path + (1,), env))
            t, path = t[0], path + (0,)
        elif stack:
            trace.append("pop")
            env = (stack.pop(),) + env
            t, path = t[0], path + (0,)
        else:
            trace.append("display")
            break
    return trace, visits


def cut(t, keep, path=()):
    if path not in keep:
        return None
    if isinstance(t, int):
        return t
    return tuple(cut(c, keep, path + (j,)) for j, c in enumerate(t))


def visible(t):
    if t == omega:
        return None
    if isinstance(t, int):
        return t
    return tuple(visible(c) for c in t)


def pairs(t, d):
    if t == (d, d):
        return 1
    return sum(pairs(u, d) for u in t) if isinstance(t, tuple) else 0


def check(r, bound, length):
    reference = None
    total = edges = classes = 0
    for p in permutations(range(r)):
        classes += 1
        d = half(p)
        x = app(d, d, *([I] * r))
        v = x
        for _ in range(1 + r):
            q, path = v, ()
            while not redex(q):
                path += (0,)
                q = q[0]
            v = one(v, path)
        for _ in range(r):
            v = one(v, (0,))
        need(v == app(x, omega), "unfolded endpoint")
        trace, _ = machine(x, length)
        if reference is None:
            reference = trace
        need(len(trace) == length and trace == reference, "unlabelled trace")

        row, seen = {x}, set()
        for depth in range(bound + 1):
            seen.update(row)
            next_row = set()
            for t in row:
                _, visits = machine(t, length)
                pruned = cut(t, visits)
                need(pruned == visible(t), "missed a non-omega site")
                need(pairs(pruned, visible(d)) == 1, "missing driver")
                if depth < bound:
                    for path, u in walk(t):
                        if redex(u):
                            next_row.add(one(t, path))
                            edges += 1
            row = next_row - seen
        total += len(seen)
    return dict(arity=r, permutations=classes, depth=bound, states=total,
                edges=edges, unfolding_steps=classes * (1 + 2*r))


if __name__ == "__main__":
    length = 320
    print(json.dumps(dict(visits=length, tests=[
        check(r, 5 if r <= 3 else 0, length) for r in range(6)
    ]), sort_keys=True, indent=2))
