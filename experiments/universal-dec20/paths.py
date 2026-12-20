"""Finite checks for single-list paths and the symmetric distance argument.

These are relation tests and exact beta contractions on toy probes. Neither
enumeration ranges over all programs. Unbounded claims need the ordinary proof.
"""
from collections import Counter
from itertools import combinations, product, permutations

from frames import D, O, I, K, f, g, fire, redexes, field, head, stats as beta
from cuts import app, lam

stats = Counter()


def graphs(n, sym=False):
    verts = range(n)
    choices = tuple(combinations(verts, 2) if sym else permutations(verts, 2))
    for mask in range(1 << len(choices)):
        r = {(x, x) for x in verts}
        for j, (x, y) in enumerate(choices):
            if (mask >> j) & 1:
                r.add((x, y))
                if sym:
                    r.add((y, x))
        yield r


def chain(r, q):
    return {(a, d) for a, b in r for c, d in q if b == c}


def one_layer(r, supports):
    # A default is always available. Match independently in both directions.
    def lift(a, b):
        return (all(any((x, y) in r for y in b) for x in a) and
                all(any((x, y) in r for x in a) for y in b))
    return {(i, j) for i, a in enumerate(supports)
            for j, b in enumerate(supports) if lift(a, b)}


def verify(n, sym=False):
    # Singleton numbered terminals first, default represented by no marker.
    verts = range(n)
    pairs = tuple(product(verts, repeat=2))
    supports = [{0, i} for i in verts]
    supports += [{0, *s} for k in range(2, n)
                 for s in combinations(range(1, n), k)]
    lifted = [(r, one_layer(r, supports)) for r in graphs(n, sym)]
    for (r, a), (s, b) in product(lifted, repeat=2):
        q = chain(r, s)
        ambient = chain(a, b)
        for i, j in pairs:
            predicted = (i, j) in q or ((i, 0) in q and (0, j) in q)
            assert ((i, j) in ambient) == predicted
            stats["two_layer_endpoints"] += 1
            if predicted and (i, j) not in q:
                stats["parallel_only"] += 1
        if not sym and q != chain(s, r):
            stats["ordered"] += 1


def distances(r, n):
    # Independent breadth first search at each source.
    out = {}
    for source in range(n):
        seen = set()
        frontier = {source}
        depth = 0
        while frontier:
            for y in frontier:
                out[source, y] = depth
            seen |= frontier
            frontier = {b for a, b in r if a in frontier} - seen
            depth += 1
    return out


def graph_metric(r, n):
    values = distances(r, n)
    return lambda i, j: values.get((i, j), float("inf"))


def verify_metrics():
    n = 4
    supports = [{0, i} for i in range(n)]
    supports += [{0, *s} for k in range(2, n)
                 for s in combinations(range(1, n), k)]
    for r in graphs(n):
        ambient = one_layer(r, supports)
        d = graph_metric(r, n)
        ad = distances(ambient, len(supports))
        for x, y in permutations(range(n), 2):
            goal = min(d(x, y), max(d(x, 0), d(0, y)))
            assert goal == ad.get((x, y), float("inf"))
            stats["directed_distances"] += 1
            stats["shortened"] += int(goal < d(x, y))
            stats["infinite"] += int(goal == float("inf"))
            if goal < d(x, y):
                assert x != 0 and y != 0

    for r in graphs(n, True):
        d = graph_metric(r, n)
        for x, y in permutations(range(n), 2):
            for k in range(n):
                if min(d(x, y), max(d(x, 0), d(0, y))) <= k:
                    continue
                u, v = (x, y) if d(x, 0) > k else (y, x)
                levels = {w: min(d(u, w), k+1) for w in range(n)}
                assert levels[u] == 0
                assert levels[v] == levels[0] == k+1
                assert all(abs(levels[i]-levels[j]) <= 1 for i, j in r)
                stats["truncated_maps"] += 1


def parts(n, r):
    start, middle = set(), set()
    for i in range(1, n):
        for anchor in (0, n):
            if abs(i-anchor) <= r:
                start.add((anchor, i))
        for j in range(1, n):
            if abs(i-j) <= r:
                middle.add((i, j))
    return start, middle, {(b, a) for a, b in start}


def boundaries():
    for k in range(1, 15):
        n = 3*k+1
        p, m, s = parts(n, 1)
        for j in range(1, k):
            left, mid, end = parts(n, j)
            p1, m1, s1 = parts(n, j+1)
            same = chain(left, s)
            assert same == {(0, 0), (n, n)}
            assert chain(mid, s) <= s1
            assert chain(left, m) <= p1
            assert chain(mid, m) <= m1
            stats["exchanges"] += 1
        for size in (3*k, n):
            start, mid, end = parts(size, k)
            value = lambda i: 0 if i <= k else 2 if i >= size-k else 1
            assert all(value(x) == value(y) for x, y in start | end)
            assert any(abs(value(x)-value(y)) == 2 for x, y in mid) == (size < n)
            stats["boundary_cases"] += 1
    for n in range(2, 61):
        k = n*(n-1)
        for length in range(k+1, 3*k+2):
            j = (length+n-1)//n
            assert (n-1)*j < length <= n*j
            stats["rescaled"] += 1


def probes():
    # A bare I is distinguishable from a frame without reading its payload.
    # Use free names for P, S. The five binders give lambda j c k i.K S.
    pick = lam(5, 6)
    assert head(app(I, K, 0, pick), 3) == 0
    frame = field(f, g, O)
    assert head(app(frame, K, 0, pick), 10) == 1
    probes = set()
    for tag in (I, K, lam(3, 2), lam(3, 0)):
        w = (app(0, D, app(O, 0, tag)),)
        assert list(redexes(w)) == [(0, 1, 0, 0)]
        assert fire(w, (0, 1, 0, 0)) == w
        probes.add(w)
        for j in (1, 2, 3):
            start = field(f, g, w, j)
            target = head(start, 6, (0, 1))
            stage_pos = (0, 1, 1, 0)
            old = target
            # Front insertion moves the wrapper to its first child.
            for i in stage_pos+(0, 1, 1):
                old = old[i]
            assert old == field(f, g, w, j-1)
            stats["visible_routes"] += 1
    assert len(probes) == 4


def main():
    verify(3)
    verify(4, sym=True)
    verify_metrics()
    boundaries()
    probes()
    assert stats["parallel_only"] and stats["shortened"] and stats["ordered"]
    print(dict(sorted(stats.items())))
    print(dict(beta))


if __name__ == "__main__":
    main()
