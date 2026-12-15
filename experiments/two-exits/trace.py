"""Tuple rotations and residue tests on finite name systems, no random inputs."""
from itertools import product
from math import factorial, gcd
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
src = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, head, need = (src[k] for k in ("app", "lam", "head", "need"))
lift = src["old"]["lift"]


def pack(xs):
    return (app(0, *(lift(x, 1) for x in xs)),)


def slot(v, m, j):
    return app(v, lam(m, m - 1 - j))


def syntax():
    checks = 0
    for m in range(1, 9):
        # F is a free letter numbered zero outside the binder of G.
        g = (pack([slot(0, m, i) for i in range(1, m)] + [app(1, slot(0, m, 0))]),)
        v = pack(list(range(1, m + 1)))
        for i in range(m):
            result = head(slot(app(g, v), m, i), m + 2)
            if i + 1 == m:
                need(result[0] == 0 and head(result[1], m + 1) == 1, "wrap")
            else:
                need(head(result, m + 1) == i + 2, "shift")
            checks += 1
    return checks


def rotations():
    inputs = returns = 0
    for k in range(1, 4):
        for f in product(range(k), repeat=k):
            fixed = [i for i in range(k) if i == f[i]]
            for m in range(1, 8):
                hits = 0
                for x in product(range(k), repeat=m):
                    y = x
                    for j in range(m):
                        need(y[0] == x[j], "phase")
                        y = y[1:] + (f[y[0]],)
                    need(y == tuple(f[a] for a in x), "coordinate law")
                    if y == x:
                        hits += 1
                    inputs += 1
                need(hits == len(fixed) ** m, "count")
                returns += hits
    return dict(inputs=inputs, returns=returns)


def phases():
    constraints = 0
    for m in range(1, 10):
        for n in range(1, 10):
            pairs = {(k % m, k % n) for k in range(m * n)}
            for i, j in product(range(m), range(n)):
                need(((i, j) in pairs) == ((i - j) % gcd(m, n) == 0), "compatibility")
                constraints += 1
    return constraints


def delays():
    checks = 0
    for m in range(1, 21):
        for time in range(1, 51):
            # Simulate only up to m. A later factorial is zero mod m.
            base = factorial(time) if time <= m else 0
            for j in range(min(50, factorial(time)) + 1):
                need((base - j) % m == (factorial(time) - j) % m, "predecessor")
                checks += 1
    return checks


def check_all():
    return dict(syntax=syntax(), rotations=rotations(), phases=phases(), delays=delays())


if __name__ == "__main__":
    result = check_all()
    need(result == json.loads((root / "results/two-exits/trace.json").read_text()), "fixture")
    print("PASS", result)
