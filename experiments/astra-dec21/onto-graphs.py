"""Finite controls for onto.md §§4-5. Python 3.9+ with assertions.

Build pairwise disjoint chains R(i,p) and a root orbit x(0),...,x(N).
Assign each terminal B_i the image of a vertex A_i. Require A_i to
have a past of length at least h_i-1 and enforce the exact kernel on
visible vertices. Skip terminal cycles with undetermined images. The
exit from x(N) stands for the rest of the root orbit. There is no
return from this exit. This is a finite test, not a proof about joins.
"""
from collections import Counter, defaultdict
from itertools import product


def preimages(edges, start):
    """All vertices at or before start, with their distance to it."""
    reached = {start: 0}
    queue = [start]
    for v in queue:
        for u in edges[v]:
            if u not in reached:
                reached[u] = reached[v] + 1
                queue.append(u)
    return reached


def models(heights, n):
    orbit = [('x', k) for k in range(n+1)]
    chains = [[('R', i, p) for p in range(h+1)] for i, h in enumerate(heights)]
    starts = [c[0] for c in chains]
    ends = [c[-1] for c in chains]
    vertices = orbit + [v for chain in chains for v in chain]
    exit_node = ('exit',)
    base = {u: v for c in [orbit, *chains] for u, v in zip(c, c[1:])}
    base[orbit[-1]] = exit_node
    sparse = all(h == 2*i+2 for i, h in enumerate(heights))
    tests = Counter()
    for targets in product(vertices, repeat=len(ends)):
        forward = dict(base)
        for _ in ends:
            for a, end in zip(targets, ends):
                if a in forward:
                    forward[end] = forward[a]
        if len(forward) != len(vertices):
            continue
        back = defaultdict(list)
        for u, v in forward.items():
            back[v].append(u)
        assert not back[orbit[0]] and not any(back[s] for s in starts)

        # Exact kernel. Joining terminal-target pairs gives the components.
        parent = {v: v for v in vertices}

        def find(v):
            while parent[v] != v:
                v = parent[v]
            return v

        for a, end in zip(targets, ends):
            parent[find(a)] = find(end)
            assert forward[a] == forward[end]
        if any(len({find(v) for v in fibre}) > 1 for fibre in back.values()):
            continue

        # A finite recursion on the required length, including on cycles.
        def has_past(v, length):
            return not length or any(has_past(u, length-1) for u in back[v])

        if not all(has_past(a, h-1) for a, h in zip(targets, heights)):
            continue
        tests['models'] += 1
        for r, x in enumerate(orbit):
            past = preimages(back, x)
            # No cycle meets a root orbit. Verify the distances and count
            # the entire past directly, without using the arrival formula.
            assert all(past[u] == past[v]+1 for v in past for u in back[v])
            arrivals = {past[s] for s in starts if s in past}
            depth = max(past.values())
            assert set(range(r+1, depth+1)) <= arrivals, (heights, targets, r)
            tests['stages'] += 1
            if sparse:
                assert len(past) <= (r*(r+1) if r else 1)
                if depth > r:
                    assert depth-r+1 <= r
                tests['sparse stages'] += 1
    return tests


if __name__ == '__main__':
    total = Counter()
    for heights in [(2,), (2, 3), (2, 4), (3, 2), (2, 2),
                    (2, 3, 4), (2, 4, 6), (2, 2, 3), (3, 3, 2), (2, 3, 3)]:
        for n in range(4):
            total.update(models(heights, n))
    print(dict(total))
    assert dict(total) == {'models': 3581, 'stages': 10716, 'sparse stages': 1348}
