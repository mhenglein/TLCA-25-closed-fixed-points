"""Closed tables test the rotation. Literal reductions test independent zero marks."""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
p = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, I, omega, need, walk, one, redex = (
    p[k] for k in ("app", "I", "omega", "need", "walk", "one", "redex"))


def rotation(c):
    # Closed function spaces deliberately identify pointwise equal values.
    a, modes = range(3), range(2)
    points = list(product(a, repeat=2))
    maps = [(0,) + row for row in points]
    for u, v in product(maps, repeat=2):
        c["tables"] += 1
        rows = [{x: (0, v[x[0]]) for x in points},
                {x: (u[x[1]], 0) for x in points}]
        for s in modes:
            for x in points:
                need(rows[s][rows[s][x]] == (0, 0), "square")
                c["squares"] += 1
        for m in range(1, 5):
            for w in product(modes, repeat=m):
                c["words"] += 1
                # Compare full iteration with a cyclic program on just one value.
                def word(x):
                    for s in reversed(w):
                        x = rows[s][x]
                    return x

                def projected(y):
                    for i in reversed(range(m)):
                        t, s = w[i-1], w[i]
                        y = 0 if t == s else (u if s else v)[y]
                    return y

                left = {x: x for x in points}
                right = {y: y for y in a}
                for _ in range(6):
                    left = {x: word(z) for x, z in left.items()}
                    right = {y: projected(z) for y, z in right.items()}
                    fixed = [x[w[-1]] for x, z in left.items() if x == z]
                    need(sorted(fixed) == [y for y, z in right.items() if z == y],
                         "return fiber")
                    c["powers"] += 1
                    c["multiple"] += len(fixed) > 1


@lru_cache(maxsize=None)
def contexts(n, d=0):
    if n == 1:
        return list(range(d+3))
    out = [(x,) for x in contexts(n-1, d+1)]
    for i in range(1, n-1):
        out.extend(app(x, y) for x, y in product(contexts(i, d), contexts(n-1-i, d)))
    return out


def fill(t, a, b, d=0):
    if isinstance(t, int):
        return a if t == d+1 else b if t == d+2 else t
    return tuple(fill(u, a, b, d+(len(t) == 1)) for u in t)


def free(t, d=0):
    if isinstance(t, int):
        return {t-d} if t >= d else set()
    return set().union(*(free(u, d+(len(t) == 1)) for u in t))


def replay(c):
    # Both modes filled by the SAME zero. Keep their open reducts separate.
    for n in range(3, 9):
        for x in contexts(n):
            if free(x) != {0, 1, 2}:
                continue
            for z in [omega, app(omega, app(I, I))]:
                t = fill(x, z, z)
                c["contexts"] += 1
                for path, u in walk(t):
                    if not redex(u):
                        continue
                    y = one(t, path)
                    c["steps"] += 1
                    at = x
                    for j in path:
                        if isinstance(at, int):
                            break
                        at = at[j]
                    if isinstance(at, int):
                        # A step inside one mark. The outside is unchanged.
                        need(free(y) == {0}, "internal erasure")
                        c["inside"] += 1
                    else:
                        v = one(x, path)
                        need(fill(v, z, z) == y, "exterior step")
                        need((0 in free(y)) == (0 in free(v)), "erasure")
                        c["exterior"] += 1
                        c["loss"] += 0 not in free(y)


def check():
    c = Counter()
    rotation(c)
    replay(c)
    return dict(sorted(c.items()))


if __name__ == "__main__":
    result = check()
    f = root / "results/diagonal-actions/trace.json"
    need(result == json.loads(f.read_text()), "fixture")
    print(result)
