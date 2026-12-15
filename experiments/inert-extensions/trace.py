"""Finite peaks for the extension on ordinary terms. No infinite-display oracle."""
from collections import Counter
from functools import cache
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
base = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
I, K, omega, app, lam, walk, redex, one, need = (
    base[k] for k in ("I", "K", "omega", "app", "lam", "walk", "redex", "one", "need"))
N = lam(2, 0)
h, a, b = (app(omega, tag) for tag in (K, I, N))
anchors = a, b


@cache
def closed(t, depth=0):
    if isinstance(t, int):
        return t < depth
    return all(closed(u, depth + (len(t) == 1)) for u in t)


@cache
def beta(t):
    # Each whole contraction also goes through the independent named routine.
    return frozenset(one(t, p) for p, u in walk(t) if redex(u))


def closure(t, steps):
    seen, todo = {t}, [t]
    while todo:
        for v in steps(todo.pop()):
            if v not in seen:
                need(len(seen) < 500, "unfinished closure")
                seen.add(v)
                todo.append(v)
    return seen


@cache
def view(t):
    need(closed(t), "open rule")
    answers = set()
    for u in closure(t, beta):
        j = 0
        while len(u) == 2 and u[0] == h:
            j += 1
            u = u[1]
        if len(u) == 1 or u in (omega, h):
            answers.add(("depth", j))
        if u == b:
            answers.add(("color", 1))
    need(len(answers) <= 1, "ambiguous test")
    return next(iter(answers), ("color", 0))


def put(t, path, v):
    if not path:
        return v
    i = path[0]
    return t[:i] + (put(t[i], path[1:], v),) + t[i+1:]


@cache
def extra(t):
    out = set()
    for p, u in walk(t):
        if closed(u):
            kind, i = view(u)
            if kind == "color" and u != anchors[i]:
                out.add(put(t, p, anchors[i]))
    return frozenset(out)


@cache
def raw(n, depth):
    # One free variable, substituted below with several possible colored terms.
    if n == 1:
        return tuple(range(depth + 1)) + (omega, K, I, N, h, a, b)
    terms = [(u,) for u in raw(n-1, depth+1)]
    for k in range(1, n-1):
        terms.extend((u, v) for u in raw(k, depth) for v in raw(n-1-k, depth))
    return tuple(terms)


def samples():
    for size in range(1, 6):
        for term in raw(size, 0):
            if closed(term):
                yield term
            else:
                for arg in (app(h, b), app(h, a), app(a, I), app(I, b)):
                    yield one(app((term,), arg), ())
    for i in range(1, 7):
        body = app(omega, *([0] * i))
        yield app((body,), app(h, b))
        for end in (h, omega, I, b, app(a, I)):
            for _ in range(i):
                end = app(h, end)
            yield end


def check():
    counts = Counter()
    for t in set(samples()):
        counts["starts"] += 1
        key = view(t)
        counts[key[0] + "_" + str(key[1])] += 1
        k, i = key
        want = (k, i + (k == "depth"))
        need(view(app(h, t)) == want, "prefix")
        for u in extra(t):
            need(view(u) == key, "replacement")
            counts["extra"] += 1
            for v in extra(t):
                need((extra(u) | {u}) & (extra(v) | {v}), "nested peak")
                counts["extra_pairs"] += 1
            for v in beta(t) - {t}:
                need((beta(u) | {u}) & closure(v, extra), "mixed peak")
                counts["mixed_pairs"] += 1

    for old, new in ((b, app(a, N)), (app(h, b), app(a, b)),
                     (app(I, b), app(a, b))):
        need(view(old) == ("color", 1) and view(new) == ("color", 0), "control")
        counts["unsafe_replacements"] += 1
    # This last term has infinite reduction closure. Check only literal unfoldings.
    w = (app(h, app(0, 0)),)
    stream = app(w, w)
    t = stream
    for i in range(16):
        t = one(t, (1,) * i)
        need(t == app(h, stream), "new layer")
        stream = t
        counts["stream_prefixes"] += 1
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    result = check()
    want = json.loads((root / "results/inert-extensions/trace.json").read_text())
    need(result == want, "fixture changed")
    print(result)
