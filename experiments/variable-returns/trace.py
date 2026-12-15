"""Finite controls for variable times. The finite actions are not lambda models."""
from collections import Counter
from itertools import product
from math import prod
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
b = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
I, K, omega, app, lam, need, head = (b[s] for s in ("I", "K", "omega", "app", "lam", "need", "head"))
R = lam(2, 0)


def pair(x, y):
    return lam(1, app(0, x, y))  # both fields closed


def fields(a, b, c, d):
    return pair(a, pair(b, pair(c, d)))


def syntax(tests):
    tags = [I, K, omega, app(omega, K)]
    for u, v, w in product(tags, repeat=3):
        t = fields(u, u, v, w)
        for mask, want in [([K], u), ([R, K], u), ([R, R, K], v), ([R, R, R], w)]:
            need(head(app(t, *mask), 3 * len(mask)) == want, "tuple")
            tests["projection_steps"] += 3 * len(mask)
        # g applied to this tuple after the field readings, last two fields arbitrary.
        for anchors in range(1, 4):
            g = lam(1, fields(u, v, I, K))
            # J applies [h t] to g and the anchors and takes d.
            code = lam(1+anchors, app(anchors, t))
            need(head(app(code, g, *tags[:anchors], K), anchors+5) == u, "saved")
            tests["saved_steps"] += anchors+5


def compose(f, g):
    return tuple(f[y] for y in g)


def orbit(g, x):
    row = []
    while x not in row:
        row.append(x)
        x = g[x]
    return row[row.index(x):]


def fixed(g):
    return {x for x, y in enumerate(g) if x == y}


def periodic(g):
    return {x for x in range(len(g)) if x in orbit(g, x)}


def actions(tests):
    a = tuple(range(5))
    for g in product(a, repeat=len(a)):
        tests["actions"] += 1
        per = periodic(g)
        lens = {x: len(orbit(g, x)) for x in per}
        primes = {q for q in (2, 3, 5) if any(d % q == 0 for d in lens.values())}
        powers = [a]
        w = g
        while w not in powers:
            powers.append(w)
            w = compose(g, w)
        for k in powers[powers.index(w):]:
            tests["periodic_powers"] += 1
            need(set(k) == per and compose(k, g) == compose(g, k), "image")
            shift = {}
            for x in per:
                r = orbit(g, x).index(k[x])
                need(shift.setdefault(lens[x], r) == r, "angle")
            if any(k[x] == g[x] and g[g[x]] != g[x] for x in a):
                tests["failed_reflection"] += 1
                need(any(p > 1 and v == 1 for p, v in shift.items()), "extra edge")
                continue
            need(all(p == 1 or r != 1 for p, r in shift.items()), "reflection")
            tests["accepted"] += 1
            points = {(v, u) for v, u in product(a, repeat=2) if (u, g[v]) == (v, u)}
            need(points == {(x, x) for x in fixed(g)}, "anchors")
            for m, l in [(0, 1), (1, 1), (1, 2), (1, 6), (1, prod(primes))]:
                z = a
                for _ in range(m):
                    z = compose(g, z)
                for _ in range(l):
                    z = compose(k, z)
                need(periodic(z) == set(z) == per, "periodic image")
                expect = {x for x in per if (m+l*shift[lens[x]]) % lens[x] == 0}
                need(fixed(z) == expect, "residues")
                if m == 1 and l == prod(primes):
                    need(fixed(z) == fixed(g), "prime product")
                if fixed(z) != fixed(g):
                    tests["extra_fixed"] += 1
                tests["words"] += 1


def check():
    tests = Counter()
    syntax(tests)
    actions(tests)
    return dict(sorted(tests.items()))


if __name__ == "__main__":
    result = check()
    need(result == json.loads((root / "results/variable-returns/trace.json").read_text()), "fixture")
    print(result)
