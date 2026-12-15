"""Parallel beta schedules for the sharp rate bounds. No search or random input."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
base = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O, check, one, redex, walk = (
    base[k] for k in ("app", "lam", "I", "K", "omega", "need", "one", "redex", "walk"))
lift = base["old"]["lift"]


def at(t, path):
    for step in path:
        t = t[step]
    return t


def parallel(t, paths):
    check(len(set(paths)) == len(paths), "redex used twice")
    check(all(redex(at(t, path)) for path in paths), "created redex")
    for path in sorted(paths, key=len, reverse=True):
        t = one(t, path)
    return t


def driver(p, q, t):
    dummy = [I] * (p - 1)
    n = lam(p + 3, app(0, app(2, app(3, *dummy, 3, 2, 1))))
    z = app(n, *dummy, n)
    w = lam(3, app(0, app(2, app(z, 2, 1))))
    z_in_w = (0, 0, 0, 1, 1, 0, 0)
    # Check even the syntactic claim of a unique redex up to the W display.
    u = z
    for j in range(p):
        paths = [pos for pos, v in walk(u) if redex(v)]
        check(paths == [(0,) * (p - j - 1)], "nonforced step on Z")
        u = one(u, paths[0])
        if j == 1:
            z2 = u
    check(u == w, "W display")
    if p == 1:
        y = parallel(app(w, q, t), [(0,), (0, 0) + z_in_w])
        inner = (0, 0, 0, 1, 1, 0)
        plan = [[(), inner, inner + (0,) + z_in_w]]
    else:
        y = app(z2, q, t)
        plan = [[(0,) * (p - j - 1)] for j in range(p - 2)]
        plan += [[(0,), (0, 0) + z_in_w + (0,) * (p - 1)],
                 [(), z_in_w + (0,) * (p - 2)]]
    u = y
    for paths in plan:
        u = parallel(u, paths)
    check(u == (app(0, app(q, y)),), "one expansion")
    return y, plan


left = (0, 0, 1)
right = (0, 1)
payload = (0, 1)
call = right + payload + (0,)
previous = right + payload + (1,) + right
f = (app(0, I),)
h = K


def pair(a, b):
    return (app(0, lift(a, 1), lift(b, 1)),)


def wrapped(n, a):
    for _ in range(n):
        a = app(f, a)
    return a


def seed(m, price):
    # Exact script of price rounds to expose m F layers. No minimality claim.
    dummy = [I] * (price - 1)
    node = lam(price, wrapped(m, app(0, *dummy, 0)))
    return app(node, *dummy, node)


def zero(a, u):
    return pair(a, (app(O, app(lift(u, 1), 0)),))


def layer(a, v):
    return pair(a, (app(O, app(0, lift(pair(h, v), 1))),))


def test(m, p, k, price, tag):
    # A rigid application of Omega stands in for J. Only insertions are tested.
    a = seed(m, price)
    body = zero(a, 0)
    for i in range(1, m):
        body = layer(wrapped(i, a), body)
    q = (pair(h, body),)
    y, plan = driver(p, q, tag)
    source = zero(a, y)
    target = source
    for i in range(1, k * m + 1):
        target = layer(wrapped(i, a), target)

    fields = [(left, 0, k * price)]
    site, pending, final = call, None, []
    contractions = 0
    for tick in range(1, k * max(price, p) + 2):
        paths = []
        keep = []
        for path, age, budget in fields:
            if age < budget:
                block, phase = divmod(age, price)
                paths.append(path + (1,) * (block * m) + (0,) * (price - phase - 1))
                keep.append((path, age + 1, budget))
        fields = keep
        if tick <= k*p:
            paths.extend(site + step for step in plan[(tick - 1) % p])
        if pending is not None:
            paths.append(pending)
        source = parallel(source, paths)
        contractions += len(paths)
        if pending is not None:
            row = pending + right
            blocks = k - (tick - 1) // p
            for i in reversed(range(m)):
                check(at(source, row + left) == wrapped(i, a), "new first field")
                fields.append((row + left + (1,) * i, 0, blocks * price))
                if i:
                    row += previous
            site, pending = row + call, None
        if tick <= k*p and tick % p == 0:
            final.append(site[:-1])
            pending = site + (0, 1)
            site = pending + (1,)
            check(at(source, site) == y, "inner call")
    source = parallel(source, final)
    check(source == target, "unfrozen literal endpoint")
    return contractions + len(final)


def tests():
    records = []
    for m, p, k, price in product((2, 3), (1, 2, 3, 5), (1, 3), (1, 4)):
        counts = [test(m, p, k, price, t) for t in (I, O, app(O, K))]
        check(len(set(counts)) == 1, "label-dependent schedule")
        records.append([m, p, k, price, k * max(price, p) + 2, counts[0]])
    return {"labels": ["I", "Omega", "Omega K"], "cases": 3 * len(records),
            "columns": ["m", "p", "k", "price", "padded_rounds", "contractions_per_label"],
            "records": records}


if __name__ == "__main__":
    out = tests()
    expected = root / "results/positive-rate/trace.json"
    check(out == json.loads(expected.read_text()), "output changed")
    print(f"PASS {out['cases']} parallel schedules")
