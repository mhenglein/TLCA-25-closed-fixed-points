"""Compare the cycle formula with the actual partition search on finite graphs.

Values -2,-1 are a,p. Nonnegative values form a cycle of length d, or
a successor ray for d=0. Vertex numbers 0,1 denote the visible a,p.
"""
from collections import Counter
from functools import cache
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
r = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
need = r["need"]


def legal(graph, strong):
    # Compute the full relation by adding reachable vertices.
    reach = [{i, *v} for i, v in enumerate(graph)]
    for k in range(len(graph)):
        for v in reach:
            if k in v:
                v.update(reach[k])
    for i, targets in enumerate(graph):
        if 0 in reach[i]:
            if any(0 not in reach[t] for t in targets):
                return False
            if strong and any(i != t and i in reach[t] for t in targets):
                return False
        elif len(targets) > 1 or i in targets:
            return False
    return not graph[0]


def folds(vals):
    """All proper coarsenings within the prescribed truth classes."""
    def extend(ids, labels):
        i = len(ids)
        if i == len(vals):
            if len(labels) < i:
                yield ids, labels
            return
        for j, val in enumerate(labels):
            if vals[i] == val:
                yield from extend(ids + (j,), labels)
        yield from extend(ids + (len(labels),), labels + (vals[i],))

    yield from extend((), ())


@cache
def exact(vals, graph, strong):
    if len(set(vals)) == len(vals):
        return 1
    best = len(vals) + 1
    for part, labels in folds(vals):
        cost = len(vals) - len(labels)
        if cost >= best:
            continue
        arrows = [set() for _ in labels]
        for i, targets in enumerate(graph):
            arrows[part[i]].update(part[j] for j in targets)
        nxt = tuple(tuple(sorted(v)) for v in arrows)
        if legal(nxt, strong):
            best = min(best, max(cost, exact(labels, nxt, strong)))
            if best == 1:
                break
    return best


def predicted(vals, graph, strong, d):
    # The initial tests have outdegree at most one.
    cycles = set()
    for i in range(len(vals)):
        path = []
        while graph[i] and i not in path:
            path.append(i)
            i, = graph[i]
        if i in path:
            cycles.add(frozenset(path[path.index(i):]))
    bound = 1
    proper = 0
    for c in cycles:
        m = len(c)
        fixed = vals[min(c)] < 0
        least = 1 if fixed else d
        need(least and not m % least, "false period data")
        proper += int(not fixed)
        if m == least or (fixed and not strong):
            continue
        # Direct absorption costs m. Proper folds require k >= 2.
        k = max((j for j in range(2, m) if not m % j and not j % least),
                default=0)
        bound = max(bound, m - k)
    return max(bound, d if proper > 1 else 1)


def graphs():
    def image(x):
        if x < 0:
            return -1
        return (x + 1) % d if d else x + 1

    for d in (0, 2, 3, 4):
        for row in product(range(-2, d or 4), repeat=4):
            if d != 0 and max(row) < 0:
                continue
            vals = (-2, -1) + row
            opts = [[()] + [(j,) for j, u in enumerate(vals)
                           if i != j and image(u) == x]
                    for i, x in enumerate(row, start=2)]
            for arrows in product(*opts):
                yield vals, ((), (0,)) + arrows, d


def decode():
    app, lam, head, omega, bits = (r[k] for k in ("app", "lam", "head",
                                                  "omega", "bits"))
    lift = r["old"]["lift"]

    def pair(x, y):
        return (app(0, lift(x, 1), lift(y, 1)),)

    l, s = bits
    tests = 0
    for n in range(1, 6):
        xs = [app(omega, lam(n, i)) for i in range(n)]
        d = (app(app(0, l), app(app(0, s), l), app(app(0, s), *xs)),)
        for i, x in enumerate(xs):
            a = pair(s, lam(n, n - 1 - i))
            b = pair(l, pair(x, omega))
            need(not any(r["redex"](u) for _, u in r["walk"](a)), "anchor")
            for t, steps in ((a, 9 + n), (b, 12)):
                need(head(app(d, t), steps) == x, "wrong decoder")
                tests += 1
    return tests


def check():
    counts = Counter()
    total = 0
    for vals, g, d in graphs():
        for strong in (False, True):
            need(legal(g, strong), "bad initial graph")
            cost = exact(vals, g, strong)
            need(cost == predicted(vals, g, strong, d), (vals, g, d, strong, cost))
            counts["strong" if strong else "weak", cost] += 1
        total += 1
    extra = []
    for m in range(2, 9):
        row = []
        for d in range(1, m + 1):
            if m % d:
                continue
            vals = (-2, -1) + tuple(-1 if d == 1 else i % d for i in range(m))
            g = ((), (0,)) + tuple((2 + (i - 1) % m,) for i in range(m))
            costs = []
            for strong in (False, True):
                best = exact(vals, g, strong)
                need(best == predicted(vals, g, strong, d), (m, d, strong, best))
                costs.append(best)
            row.append([d, *costs])
        extra.append([m, row])
    return dict(graphs=total, widths=[[*k, v] for k, v in sorted(counts.items())],
                cycles=extra, decoding=decode())


if __name__ == "__main__":
    result = check()
    print(json.dumps(result, sort_keys=True))
    out = root / "results/conversion-order/trace.json"
    need(result == json.loads(out.read_text()), "stored result differs")
