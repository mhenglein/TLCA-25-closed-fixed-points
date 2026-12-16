"""Exact local beta traces. Run with Python 3, no packages or file writes."""
from collections import Counter
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
lib = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, code, one, walk, redex, need = (
    lib[k] for k in ("app", "lam", "code", "one", "walk", "redex", "need"))
I, J, K, omega = (lib[k] for k in ("I", "J", "K", "omega"))
lift = lib["old"]["lift"]
counts = Counter()


def pair(a, b):
    return (app(0, lift(a, 1), lift(b, 1)),)


def step(t, pos, group):
    counts[group] += 1
    return one(t, pos)  # compare named and de Bruijn results


def head(t, group, prefix=()):
    tree = t
    for i in prefix:
        tree = tree[i]
    path = prefix
    while not redex(tree):
        need(isinstance(tree, tuple) and len(tree) == 2, "stuck head")
        path, tree = path + (0,), tree[0]
    return step(t, path, group)


def first_binder(t):
    for _ in range(500):
        if len(t) == 1:
            return t
        t = head(t, "dispatch")
    raise RuntimeError("inconclusive head trace")


def numeral(i, noisy):
    t = K
    for _ in range(i):
        t = lam(2, app(0, app(I, t) if noisy else t))
    return t


def dispatch():
    half = lam(2, app(0, app(1, 1, 0)))
    theta = app(half, half)
    # r n t k. n (k t) (m. r m (z s. s t) k)
    body = lam(4, app(2, app(0, 1), (app(4, 0, lam(2, app(0, 4)), 1),)))
    # Keep opaque terms (with real redexes) on both sides.
    key, evaluator = app(I, K), app(I, omega)
    k = lam(2, app(0, key, app(evaluator, 1)))
    for i in range(6):
        for pad in range(3):
            n = numeral(i, bool(pad))
            for _ in range(pad):
                n = app(I, n)
            t = app(theta, body, n, K, k)
            need(first_binder(t) == pair(key, app(evaluator, numeral(i, False))),
                 "noncanonical program in a print")
            counts["dispatch_cases"] += 1


def rotation(period):
    def select(i):
        return lam(period, period - i - 1)
    selectors = [select(i) for i in range(period)]
    rotate = lam(3, app(0, app(2, *selectors[1:], selectors[0]), 1))
    return selectors, rotate

def driver(period, phase, label, guards):
    selectors, rotate = rotation(period)
    tag = label if period == 1 else pair(selectors[phase], label)
    adv = 1 if period == 1 else app(1, rotate)
    args = (I,) * guards
    u = lam(4, app(2, J, app(3, *args, 3, 2, adv), 0))
    n = lam(guards, u)
    q = (pair(app(I, 0), omega),)  # retain both redexes
    c = code(q)

    def probe(t):
        return app(n, *args, n, c, t)

    t = probe(app(I, tag))
    for i in range(guards):
        paths = [p for p, s in walk(t) if redex(s) and p[:1] != (1,)]
        need(paths == [(0,) * (guards - i + 2)], "unprotected driver")
        if i == 0:
            t = step(t, (1,), "reduce_tag")
        t = head(t, "guard")
    need(t == app(u, n, c, tag), "restart")
    for _ in range(3):
        t = head(t, "enter")
    v = tag if period == 1 else app(tag, rotate)
    need(t == (app(c, J, probe(v), 0),), "wrong first binder")
    if period > 1:
        p = (0, 0, 1, 1)  # tag of the new recursive call
        for _ in range(3):
            t = head(t, "rotate", p)
        for _ in range(period):
            t = head(t, "rotate", p + (0, 0, 1))
        v = pair(selectors[(phase + 1) % period], label)
        need(t == (app(c, J, probe(v), 0),), "rotation")
    p = (0, 0, 0)
    t = step(t, p, "decode")
    for path in lib["restore"](t[0][0][0], q):
        t = step(t, p + path, "decode")
    t = step(t, (0, 0), "decode")
    t = step(t, (0,), "decode")
    need(t == pair(app(I, probe(v)), omega), "changed an old redex")
    counts["driver_cases"] += 1


if __name__ == "__main__":
    dispatch()
    for period in (1, 2, 3):
        for phase in range(period):
            for label in (I, omega, app(omega, K)):
                for guards in (1, 4, 13):
                    driver(period, phase, label, guards)
    print(json.dumps(dict(counts), indent=2, sort_keys=True))
