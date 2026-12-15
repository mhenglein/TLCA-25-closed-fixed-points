"""Test the last bad depth argument against circular identifications.

The last layer is distinct and protected. All earlier raw pairs are
computed using the proposed quotient itself. Permit even all diagonals
to link to the default when testing whether an extra equality is explained.
"""
from itertools import product
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
r = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
need = r["need"]


def partitions(n):
    def extend(t, blocks):
        if len(t) == n:
            yield t
            return
        for i in range(blocks + 1):
            yield from extend(t + (i,), max(i + 1, blocks))

    yield from extend((), 0)


def close(labels, entries, markers, links):
    """Start again from printed edges, comparing actual ordered pairs."""
    parent = list(range(len(labels)))

    def find(i):
        while parent[i] != i:
            i = parent[i]
        return i

    def merge(i, j):
        i, j = sorted((find(i), find(j)))
        parent[j] = i

    for i, j in links:
        merge(i, j)
    seen = {}
    for i, (x, y) in enumerate(entries):
        a = labels[x] if x >= 0 else x
        b = labels[y] if y >= 0 else y
        if a == b:
            merge(i, 0)
        merge(i, seen.setdefault((a, b), i))
    for j in range(1, markers + 1):
        # First field k, second a fresh normal marker.
        merge(j, seen.setdefault((labels[0], ("normal", j)), j))
    return tuple(find(i) for i in range(len(labels)))


def diagram(rows, depth, selected, colors):
    t = max(colors)
    # 0 is k, 1..t are the fresh tokens, the rest are positions.
    start = 1 + t
    entries = [(0, 0)] + [(-10_000 - 2*i, -10_001 - 2*i) for i in range(t)]
    for j in range(rows * depth):
        first = start + 2*j + 2 if (j+1) % depth else -2*j - 1
        other = first + (1 if first > 0 else -1)
        entries.extend(((first, other), (other, first)))
    links = tuple(zip((start+i for i in selected), colors[1:]))
    base = list(range(len(entries)))
    for i, k in links:
        base[i] = k
    return entries, links, base


def test(rows, depth):
    n = rows * depth
    trials = coarse = 0
    max_blocks = 1 + (2*n if n <= 3 else n)
    parts = {i: list(partitions(i)) for i in range(1, max_blocks + 1)}
    for choice in product((-1, 0, 1), repeat=n):
        selected = [2*i+x for i, x in enumerate(choice) if x >= 0]
        for colors in parts[len(selected) + 1]:
            trials += 1
            entries, links, base = diagram(rows, depth, selected, colors)
            t = max(colors)
            idx = {x: i for i, x in enumerate(sorted(set(base)))}
            # Greatest possible equality, keeping terminal inputs external.
            y = (0,) * len(base)
            while True:
                nxt = close(y, entries, t, links)
                if nxt == y:
                    break
                y = nxt
            need(y == tuple(base), (choice, colors, y, base))
            if n <= 3:
                # Directly try every quotient coarser than the assignment.
                for q in parts[len(idx)]:
                    coarse += 1
                    vals = tuple(q[idx[x]] for x in base)
                    z = close(vals, entries, t, links)
                    plausible = all(z[i] == z[j] for i, v in enumerate(vals)
                                    for j in range(i) if v == vals[j])
                    if plausible:
                        need(z == tuple(base), (choice, colors, vals, z))
    return [rows, depth, trials, coarse]


def readers():
    # Three inputs from a sparse set, two other names and k.
    survivors = []
    for out in product(range(6), repeat=3):
        if all(out[i] == out[j] or {out[i], out[j]} == {i, j}
               for i in range(3) for j in range(i)):
            survivors.append(out)
    need(len(survivors) == 7 and (0, 1, 2) in survivors, "triple")
    # Deliberately assign both siblings at depth 1 to k.
    entries, links, base = diagram(1, 2, [2, 3], (0, 0, 0))
    need(close(base, entries, 0, links) == (0, 0, 0, 0, 0), "twin control")
    return len(survivors)


def delay():
    # Normal q decodes to a closed term on I. In the half, q is a variable.
    app, lam, one, redex, walk, I, omega = (
        r[k] for k in ("app", "lam", "one", "redex", "walk", "I", "omega"))
    steps = 0
    for h in range(13):
        def call(v, q):
            return app(v, *([I]*h), v, q)
        half = lam(2, app(0, I, call(1, 0)))
        seed = lam(h, half)
        q = r["code"](omega)
        point = call(seed, q)
        cur = point
        for _ in range(h):
            paths = [p for p, t in walk(cur) if redex(t)]
            need(len(paths) == 1, "extra step before release")
            cur = one(cur, paths[0])
            steps += 1
        need(cur == app(half, seed, q), "wrong release")
        for p in ((0,), ()):
            cur = one(cur, p)
            steps += 1
        need(cur == app(q, I, point), "changed recursive call")
    return steps


def check():
    return dict(cases=[test(a, b) for a, b in ((1, 1), (1, 2), (1, 3),
                                                (3, 1), (2, 2), (1, 5))],
                triple_maps=readers(), twin_control=True, delay_steps=delay())


if __name__ == "__main__":
    result = check()
    print(json.dumps(result, sort_keys=True))
    out = root / "results/stationary-readings/trace.json"
    need(result == json.loads(out.read_text()), "stored result differs")
