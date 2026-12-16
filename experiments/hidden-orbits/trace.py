"""Check the isolated sets. Replay each contraction with two substitutions."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
probe = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, need, one, walk, redex, I, K, omega = (
    probe[k] for k in ("app", "lam", "need", "one", "walk", "redex", "I", "K", "omega"))
lift = probe["old"]["lift"]
C = lam(3, 0)
D = lam(2, app(1, 1, 0, I))
Z = app(omega, K)


def pair(a, b):
    return lam(1, app(0, lift(a, 1), lift(b, 1)))


def tag(k, d, t):
    test = lam(1, app(lift(t, 1), *([0] * k)))
    return pair(d, app(d, C, t, K, I, I, D, D, test))


def head(t, prefix=()):
    u, path = t, prefix
    for i in prefix:
        u = u[i]
    while not redex(u):
        need(isinstance(u, tuple) and len(u) == 2, "no head step")
        path += (0,)
        u = u[0]
    return one(t, path)


def verify(k):
    e = lam(2, app(1, 1, 0, tag(k, 1, 0)))
    need(not any(redex(u) for _, u in walk(e)), "half not normal")
    # With d,t free the first projection must give d.
    fst = app(tag(k, 1, 0), K)
    for _ in range(3):
        fst = head(fst)
    need(fst == 1, "first projection")
    u = pair(e, app(D, D, I))
    costs = []
    for i in range(k):
        p = lam(k, k-1-i)
        x = app(e, e, p)
        t = head(head(x))
        need(t == app(x, tag(k, e, p)), "literal unfolding")
        # Reduce only in the second field of the emitted Church pair.
        h = (1, 0, 1)
        for count in range(1, 30):
            t = head(t, h + (0,))
            if t[1][0][1][0] == app(D, D):
                break
        else:
            raise RuntimeError("failed to expose the hidden application")
        for _ in range(k):
            t = head(t, h + (1, 0))
        need(t == app(x, u), "did not emit the required U")
        costs.append(2 + count + k)
    return dict(size=k, projection_steps=3, unfoldings=costs), e, u


def check_layers(start, half, bound, point):
    row, seen, edges = {start}, set(), 0
    for depth in range(bound + 1):
        new = set()
        seen.update(row)
        for t in row:
            cells = list(walk(t))
            need(any(v == app(half, half) for _, v in cells) == point, "pair")
            if not point:
                need(all(v != Z for _, v in cells), "probe appeared")
            if depth < bound:
                for path, v in cells:
                    if redex(v):
                        new.add(one(t, path))
                        edges += 1
        row = new - seen
    return dict(depth=bound, states=len(seen), steps=edges)


if __name__ == "__main__":
    trials = [verify(k) for k in range(1, 9)]
    _, e, u = trials[1]
    tests = [check_layers(u, e, 6, False)]
    for p in (K, lam(2, 0)):
        tests.append(check_layers(app(e, e, p), e, 5, True))
    print(json.dumps(dict(points=[entry[0] for entry in trials], binary=tests),
                     sort_keys=True, indent=2))
