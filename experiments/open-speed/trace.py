"""Finite labelled head traces and literal closed examples, without a zero oracle."""
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
base = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O, check, one, redex, walk = (
    base[k] for k in ("app", "lam", "I", "K", "omega", "need", "one", "redex", "walk"))


@dataclass(frozen=True)
class Term:
    data: int | tuple
    rank: int = 0
    tokens: frozenset = frozenset()


def fresh(t):
    return Term(t if isinstance(t, int) else tuple(map(fresh, t)))


def erase(t):
    return t.data if isinstance(t.data, int) else tuple(map(erase, t.data))


def bump(t, r, marks):
    return Term(t.data, max(t.rank, r), t.tokens | marks)


def transform(t, fn, depth=0):
    if isinstance(t.data, int):
        return fn(t, depth)
    return Term(tuple(transform(a, fn, depth + (len(t.data) == 1)) for a in t.data),
                t.rank, t.tokens)


def beta(t, path, token=None):
    if path:
        i = path[0]
        return Term(t.data[:i] + (beta(t.data[i], path[1:], token),) + t.data[i+1:],
                    t.rank, t.tokens)
    binder, argument = t.data
    rank = binder.rank + 1
    new = frozenset() if token is None else frozenset({token})
    arg = bump(argument, rank, new)

    def put(v, d):
        if v.data != d:
            return Term(v.data - (v.data > d), v.rank, v.tokens)

        def lift(x, k):
            return Term(x.data + d * (x.data >= k), x.rank, x.tokens)

        return bump(transform(arg, lift), v.rank, v.tokens)

    return bump(transform(binder.data[0], put), max(rank, t.rank), new | t.tokens)


def step(t, path, token=None):
    u = beta(t, path, token)
    check(erase(u) == one(erase(t), path), "substitution")
    return u


def develop(t):
    paths = [p for p, x in walk(erase(t)) if redex(x)]
    for path in sorted(paths, key=len, reverse=True):
        t = step(t, path)
    return t


def trace(t, layers, closed=False):
    out = []
    for j in range(layers):
        segment = []
        for k in range(64):
            raw = erase(t)
            # All closed samples are explicit P P. The one head step reaches
            # an application with binderless operator R(P), verified separately.
            if (closed and not redex(raw)) or (not closed and raw[0] == 0):
                out.append(segment)
                t = t.data[1]
                break
            path, h = (), raw
            while not redex(h):
                path, h = path + (0,), h[0]
            binder = t
            for i in path + (0,):
                binder = binder.data[i]
            segment.append((binder.rank, len(path)+1, tuple(sorted(binder.tokens))))
            t = step(t, path, (j, k))
        else:
            raise RuntimeError("UNKNOWN at segment bound")
    return out


def projection(src, dst, d):
    # Drop low ranks and compare surviving supply edges using their new positions.
    rename = {}
    for j, segment in enumerate(src):
        survivors = [k for k, e in enumerate(segment) if e[0] >= d]
        for i, k in enumerate(survivors):
            rename[j, k] = (j, i)
    for a, b in zip(src, dst, strict=True):
        expected = [(r, w, tuple(rename[x] for x in ts if x in rename))
                    for r, w, ts in a if r >= d]
        check(expected == b, "survival or token edge")
    return len(rename)


def free_tests():
    delta = (app(1, app(0, 0)),)
    curry = app(delta, delta)
    theta = lam(2, app(0, app(1, 1, 0)))
    tur = app(theta, theta, 0)
    twice = (app(1, app(1, app(0, 0))),)
    a = (app(1, 0),)
    under = (app(2, app(0, 0)),)
    marked = app((app(0, app(0, app(under, under))),), a)
    samples = [curry, tur, app(twice, twice), marked, app(I, curry)]
    for n in range(1, 5):
        node = lam(n, app(n, app(n-1, *reversed(range(n)))))
        samples.append(app(node, *([node] * n)))
    count, summaries = 0, []
    for sample in samples:
        t = fresh(sample)
        src = trace(t, 12)
        summaries.append([[r for r, _, _ in stage] for stage in src[:6]])
        for d in range(1, 5):
            t = develop(t)
            count += projection(src, trace(t, 12), d)
    check(summaries[0] == [[i] for i in range(6)], "Curry slope")
    check(summaries[1] == [[i, i+1] for i in range(6)], "Turing slope")
    check(summaries[2] == [[0], [], [1], [], [2], []], "proper period")
    return {"survivors": count, "ranks_first_six_layers": summaries}


def head_to(t, target):
    for i in range(96):
        if t == target:
            return i
        path, q = (), t
        while not redex(q):
            path, q = path + (0,), q[0]
        t = one(t, path)
    raise RuntimeError("UNKNOWN at guard bound")


def tests():
    data = free_tests()
    prices = []
    for z, k, label in product((O, app(O, I), app(O, O)), range(1, 7), (I, K, O, app(O, K))):
        a = lam(2*k+2, z)
        v = (app(0, a, label),)
        guard = app(0, v, *([I] * (k-1)))
        p = (app(guard, app(0, 0)),)
        x = app(p, p)
        target = app(p, v, *([I] * (k-1)))
        check(one(x, ()) == app(target, x), "literal unroll")
        prices.append(head_to(target, z))
        seen = trace(fresh(x), 8, closed=True)
        check(seen[0] == [(0, 1, ())], "first event")
        for j in range(1, 8):
            r, w, ts = seen[j][0]
            check(len(seen[j]) == w == 1 and r == j and (j-1, 0) in ts, "supply")
    data["closed_traces"] = len(prices)
    data["guard_head_steps"] = sorted(set(prices))
    return data


if __name__ == "__main__":
    out = tests()
    check(out == json.loads((root / "results/open-speed/trace.json").read_text()), "fixture")
    print("PASS", out["closed_traces"], "closed traces and",
          out["survivors"], "surviving open events")
