"""Wrapper syntax, moving digits and two independent tests for finite returns."""
from itertools import product
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
tool = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O, need, one, head = (
    tool[k] for k in ("app", "lam", "I", "K", "omega", "need", "one", "head"))
lift = tool["old"]["lift"]
D = lam(3, app(2, 2, 1, 0))


def pair(s, t):
    return lam(1, app(0, lift(s, 1), lift(t, 1)))


def eta(j, t):
    return lam(j, app(lift(t, j), *reversed(range(j))))


def syntax():
    step = lam(3, app(2, app(1, 0)))
    rows = 0
    for j, payload in product(range(6), (I, K, O, app(O, O))):
        ctr = 0
        for _ in range(j):
            ctr = app(1, ctr)
        p = eta(j, app(O, payload))
        t = head(app(lam(2, ctr), step, I, app(O, payload)), 2)
        for i in range(j):
            t = one(one(t, (0,) * (1 + i)), (0,) * i)
        t = one(t, (0,) * j)
        need(t == p, "iterator")
        loop = app(D, D, p, I)
        need(head(loop, 3) == loop, "three-step return")
        base = pair(I, loop)
        need(head(app(base, K), 3) == I, "first field")
        need(head(app(base, lam(2, 0)), 3) == loop, "second field")
        rows += 1
    # Unfold the stream, then compare it to the one-place shift.
    u = lam(1, pair(O, app(0, 0)))
    s = app(u, u)
    v = lam(2, app(1, 1, pair(eta(1, O), 0)))
    q = app(v, v, s)
    need(one(q, (1,)) == app(v, v, pair(O, s)), "initial stream")
    need(head(q, 2) == app(v, v, pair(eta(1, O), s)), "shift")
    return rows


def act(g, w, x):
    for i in w:
        x = g[i][x]
    return x


def recurrent(g):
    n = len(g[0])
    edges = {(x, mode[x]) for x in range(n) for mode in g}
    for k in range(n):
        edges |= {(x, y) for x, b in edges for a, y in edges if b == a == k}
    return {x for x, y in edges if x == y}


def tables():
    """Enumerate tables independently of the first projections."""
    words = [w for k in range(1, 5) for w in product(range(2), repeat=k)]
    xs = range(4)
    checked = hypotheses = rotations = 0
    control = None
    for g in product(product((0, 1), repeat=4), product((2, 3), repeat=4)):
        p = recurrent(g)
        extra = p - recurrent([g[0]]) - recurrent([g[1]])
        if control is None and extra:
            control = [list(g[0]), list(g[1]), sorted(extra)]
        by_words = set()
        for w, x in product(words, xs):
            if act(g, w, x) == x:
                by_words.add(x)
                y = act(g, w[:-1], x)
                need(act(g, w[-1:] + w[:-1], y) == y, "rotation")
                rotations += 1
        need(by_words == p, "positive transitive closure")
        checked += 1
        for l in product(range(2), repeat=4):
            if len(set(l)) != 2:
                continue
            if any((mode[x] == mode[y]) !=
                   (x == y or (x in p and y in p and l[x] == l[y]))
                   for mode, x, y in product(g, xs, xs)):
                continue
            for f in product(range(2), repeat=2):
                if any(l[mode[x]] != f[l[x]] for mode, x in product(g, xs)):
                    continue
                hypotheses += 1
                for w in words:
                    actual = {x for x in xs if act(g, w, x) == x}
                    target = {a for a in range(2) if act([f], [0] * len(w), a) == a}
                    need({l[x] for x in actual} == target and len(actual) == len(target),
                         "fixed count")
                    need(all(x // 2 == w[-1] for x in actual), "last mode")
    need(control is not None and hypotheses > 0, "empty finite control")
    return {"counts": [checked, rotations, hypotheses, hypotheses * len(words)],
            "without_kernel": control}


def tests():
    return {"syntax": syntax(), "tables": tables()}


if __name__ == "__main__":
    result = tests()
    need(result == json.loads((root / "results/wrapper-pairs/trace.json").read_text()),
         "recorded output changed")
    print("PASS", result)
