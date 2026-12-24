"""Finite tests for route-c-feedback-cost.md. No beta-equality oracle."""
from itertools import product


def graph(lengths, rows):
    """One-based signed row IDs. A block moves its listed inputs in parallel."""
    deps = {}
    for i, row in enumerate(rows, 1):
        slots = []
        for block in row:
            width = max((lengths[abs(j)-1] for j in block), default=0)
            for s in range(1, width+1):
                step = set()
                for j in block:
                    n = lengths[abs(j)-1]
                    if s <= n:
                        step.add((abs(j), s if j > 0 else n+1-s))
                slots.append(step)
        n = lengths[i-1]
        if len(slots) > 2*n:
            return None
        slots += [set() for _ in range(2*n-len(slots))]
        for r in range(1, n+1):
            deps[i, r] = slots[n-r] | slots[n+r-1]
    return deps


def passes(deps):
    if deps is None:
        return False
    live = {x for x in deps if x[1] != 1}
    while live:
        rest = {x for x in live if deps[x] & live}
        if rest == live:
            return False
        live = rest
    return True


def check_walks(lengths, rows, deps):
    # Independently expand every vertex, including under reversed inputs,
    # then compare actual adjacent coordinate differences with graph().
    for i, row in enumerate(rows, 1):
        vertices = []
        cursor = {}
        for k, block in enumerate(row):
            for pos, j in enumerate(block):
                cursor[k, pos] = (abs(j), 0 if j > 0 else lengths[-j-1])
        vertices.append(cursor.copy())
        for k, block in enumerate(row):
            while True:
                old = cursor.copy()
                for pos, j in enumerate(block):
                    t, v = cursor[k, pos]
                    cursor[k, pos] = t, max(0, min(lengths[t-1], v+(1 if j > 0 else -1)))
                if old == cursor:
                    break
                vertices.append(cursor.copy())
        n = lengths[i-1]
        if len(vertices) > 2*n+1:
            assert deps is None
            return
        vertices += [cursor]*(2*n+1-len(vertices))
        if deps is None:
            continue
        for r in range(1, n+1):
            used = set()
            for a, b in ((n-r+1, n-r), (n+r-1, n+r)):
                for key in cursor:
                    j, u = vertices[a][key]
                    _, v = vertices[b][key]
                    if u != v:
                        assert abs(u-v) == 1
                        used.add((j, max(u, v)))
            assert used == deps[i, r]
    assert deps is not None
    # Independent cycle test by transitive closure on the outer vertices.
    outer = {v for v in deps if v[1] > 1}
    edges = {(v, w) for v in outer for w in deps[v] & outer}
    for k in outer:
        edges |= {(v, w) for v in outer for w in outer
                  if (v, k) in edges and (k, w) in edges}
    assert passes(deps) == all(v != w for v, w in edges)


def small():
    counts = [0, 0, 0]
    blocks = [(1,), (-1,), (2,), (-2,), (1, -2), (-1, 1)]
    for lengths in product(range(1, 4), repeat=2):
        for a, b, c, d in product(blocks, repeat=4):
            rows = [[a, b, c], [d]]
            deps = graph(lengths, rows)
            check_walks(lengths, rows, deps)
            counts[0 if deps is None else 1+passes(deps)] += 1
    assert all(counts)
    # Same lengths and multiplicities. A single reversal traps an outer edge.
    assert passes(graph([2, 1], [[(1,), (2,), (2,)], [(1,)]]))
    assert not passes(graph([2, 1], [[(-1,), (2,), (2,)], [(1,)]]))
    return counts


def cycles():
    for depth in range(1, 11):
        n = 2**depth
        lengths = [n >> i for i in range(1, depth+1)]
        rows = [[(depth if k % 2 else -depth,) for k in range(n)]]
        rows.extend([[(-i,)] for i in range(1, depth)])
        assert passes(graph(lengths, rows))
        rows[0].append((depth,))
        assert graph(lengths, rows) is None
        # Nonexpansive distance arithmetic alone allows equality.
        assert 2*lengths[0] == n*lengths[-1]
        assert all(2*y == x for x, y in zip(lengths, lengths[1:]))
    # A bounded scalar path supports all the critical halvings as maps.
    for n in (2, 4, 8, 16):
        def D(x, y):
            return abs(x-y)//2
        for x, y, p, q in product(range(n+1), repeat=4):
            assert abs(D(x,y)-D(p,q)) <= max(abs(x-p), abs(y-q))
            assert D(x,x) == 0
        x = n
        while x > 1:
            x = D(0, x)
        assert x == 1
        # Joining n translated unit changes recovers the original endpoints.
        assert [min(n, i+x) for i in range(n)] == list(range(1, n+1))


if __name__ == "__main__":
    print("too long, outer cycle, certified:", small())
    cycles()
    print("10 dyadic depths, extra-step controls and scalar controls passed")
