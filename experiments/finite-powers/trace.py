"""Finite graphs for the column construction. No assumption of precompleteness here."""
from collections import Counter
from itertools import product
from pathlib import Path
import json


def check(ok, msg):
    if not ok:
        raise AssertionError(msg)


def closure(arrows, c):
    # Two anchors 0,1 and disjoint intervals of heights [d,2d) with d = 2^(e+1).
    end = 2 << len(arrows)
    par = list(range(end))

    def root(i):
        while par[i] != i:
            i = par[i]
        return i

    def join(i, j):
        par[root(i)] = root(j)

    step = [0, 1]
    for i, edge in enumerate(arrows):
        d = 2 << i
        step.extend([*range(d+1, 2*d), d])
        for x in range(max(d, 2 << edge[0]) if isinstance(edge, tuple) else d):
            if isinstance(edge, int):
                join(d+x, edge)
            if isinstance(edge, tuple):
                j, l = edge
                t = 2 << j
                join(d+x % d, t+(x+l) % t)
    # Independently follow the function from each vertex to check the cycle rule.
    for i in range(len(arrows)):
        v, w, seen = i, 0, {}
        while v not in seen and isinstance(arrows[v], tuple):
            seen[v] = w
            v, l = arrows[v]
            w += l
        if v in seen and seen[v] < w:
            if (w-seen[v]) % (2 << v) == 0:
                c["multiple_weight"] += 1
            for x in range(2 << v, 4 << v):
                join(x, 0)
    pairs = {(root(i), root(j)) for i, j in enumerate(step)}
    g = dict(pairs)
    check(len(g) == len(pairs) == len(set(g.values())), "permutation")
    check(root(0) != root(1), "anchors")
    return g, [root(i) for i in range(end)]


def prediction(edges, c):
    graph = [[] for _ in edges]
    for i, e in enumerate(edges):
        if isinstance(e, tuple):
            j, l = e
            graph[i].append((j, l))
            graph[j].append((i, -l))
    seen = set()
    periods = [1, 1]
    for m in range(len(edges)):
        if m in seen:
            continue
        c["components"] += 1
        shifts, stack, keep = {m: 0}, [m], True
        while stack:
            i = stack.pop()
            seen.add(i)
            if isinstance(edges[i], int):
                keep = False
            for j, l in graph[i]:
                if j in shifts:
                    if shifts[j] != shifts[i]+l:
                        keep = False
                else:
                    shifts[j] = shifts[i]+l
                    stack.append(j)
        if keep:
            periods.append(2 << m)
    return periods


def run():
    c = Counter()
    for n in (1, 2, 3, 4):
        options = [None, 0, 1, *product(range(n), (0, 1, 2))]
        for edges in product(options, repeat=n):
            c["graphs"] += 1
            g, roots = closure(edges, c)
            want = prediction(edges, c)
            for p in (1, 2, 3, 4, 6, 8, 12, 16):
                fixed = {v for v, x in g.items() if x == v}
                if p > 1:
                    fixed = set()
                    for v in g:
                        w = v
                        for _ in range(p):
                            w = g[w]
                        if w == v:
                            fixed.add(v)
                length = min(len(roots), 2*(p & -p))
                check(set(roots[:length]) == fixed, "spanning list")
                check(sum(x for x in want if p % x == 0) == len(fixed), "power count")
                c["power_checks"] += 1
                c["redundant"] += len(fixed) < length
    return dict(sorted(c.items()))


if __name__ == "__main__":
    f = Path(__file__).resolve().parents[2] / "results/finite-powers/trace.json"
    got = run()
    check(got == json.loads(f.read_text()), "fixture")
    print(got)
