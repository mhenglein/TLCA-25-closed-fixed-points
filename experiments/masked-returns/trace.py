"""Exhaust small parallel steps and replay a later specialization of two copies."""
from functools import cache
from itertools import count, product
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
cut = runpy.run_path(str(root / "experiments/labelled-cut/trace.py"))
probe = cut["probe"]
label, plain, at, step, depth, app, lam, I, K, omega, need = (
    cut[k] for k in ("label", "plain", "at", "step", "depth", "app", "lam", "I",
                     "K", "omega", "need"))
lift = probe["old"]["lift"]


@cache
def terms(size, scope):
    if size == 1:
        return tuple(range(scope))
    return (tuple((b,) for b in terms(size-1, scope+1))
            + tuple(product_term for k in range(1, size-1)
                    for product_term in product(terms(k, scope), terms(size-k-1, scope))))


def positions(t, p=()):
    yield p, t
    if isinstance(t[1], tuple):
        for i, c in enumerate(t[1]):
            yield from positions(c, p+(i,))


def shape(t):
    # Bound indices unchanged, free names in order of first appearance.
    names = {}

    def walk(s, n):
        if isinstance(s, int):
            return s if s < n else ("v", names.setdefault(s-n, len(names)))
        return tuple(walk(c, n+(len(s) == 1)) for c in s)

    return walk(t, 0)


def check(result):
    ns = list(positions(result))
    shapes = {}
    for p, t in ns:
        n = t[0][-1]
        key = shape(plain(t))
        need(shapes.setdefault(n, key) == key, "distinct copies")
    for p, t in ns:
        need(depth(t[0]).keys() & shapes.keys() == {t[0][-1]}, "mixed destinations")
    return len(ns) > len(shapes)


def developments():
    totals = [0, 0, 0, 0]
    for n in range(1, 9):
        for s in terms(n, 1):
            totals[0] += 1
            ps = sorted((p for p, v in probe["walk"](s) if probe["redex"](v)),
                        key=len, reverse=True)
            for bits in range(1, 1 << len(ps)):
                w = label(s, count())
                totals[1] += 1
                for i, p in enumerate(ps):
                    if bits & (1 << i):
                        w = step(w, p)
                        totals[2] += 1
                totals[3] += check(w)
    return totals


def path_origins(t, p):
    return set().union(*(depth(at(t, p[:k])[0]) for k in range(len(p)+1)))


def example():
    # Stand-in labels L(x)=λa.a x. The first copy is discarded, the second exposed.
    def box(x):
        return (app(0, lift(x, 1)),)

    def pair(x, y):
        return (app(0, lift(x, 1), lift(y, 1)),)

    d = lam(2, pair(box(1), 0))
    snd = lam(2, 0)
    src = app((app(0, omega, I, snd, app(0, K, I)),), d)
    w = step(label(src, count()), ())
    need(check(w), "no copies")
    for p in ((0, 0, 0), (0, 0), (1, 0), (1,)):
        w = step(w, p)
    first, second = (0, 0, 0, 0, 1), (1, 0, 0, 1)
    a, b = at(w, first), at(w, second)
    need(plain(a) == box(omega) and plain(b) == box(K), "specialization")
    need(a[0][-1] == b[0][-1], "unshared binder")
    required = path_origins(w, first)
    for p in ((0,), (0, 0), (0,), ()):
        w = step(w, p)
    need(plain(w) == pair(box(K), I), "final value")
    need(required <= path_origins(w, (0, 0, 1)), "missed ancestor")
    return dict(steps=9, covering_origins=len(required), shared_binder=a[0][-1])


def main():
    n, p, s, c = developments()
    print(json.dumps(dict(terms=n, nonempty_parallel=p, contractions=s, copied=c,
                          specialization=example()), sort_keys=True))


if __name__ == "__main__":
    main()
