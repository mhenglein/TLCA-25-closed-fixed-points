"""Finite controls for notes/route-c-counts.md. No lambda models assumed."""

from itertools import product


def cube(xs, gate, d):
    """Copy by rank, sweep each coordinate, then read a maximal chain."""
    m = len(xs) - 1
    assert d >= m
    cells = [xs[i.bit_count()] for i in range(1 << m)]
    for step in range(d):
        k = step % m
        for i in range(1 << m):
            j = i | (1 << k)
            if i != j:
                cells[i], cells[j] = gate[cells[i], cells[j]]
    return tuple(cells[(1 << i) - 1] for i in range(m + 1))


def laws(gate):
    edges = set(gate.values())
    square = all(set(zip(gate[x, y], gate[u, v])) <= edges
                 for (x, u), (y, v) in product(edges, repeat=2))
    overlap = all(gate[x, y][1] == gate[y, z][0]
                  for x, y in edges for t, z in edges if t == y)
    return square, overlap


def check(gate, n, d):
    assert all(laws(gate))
    domain = {x for x, _ in gate}
    edges = set()
    for start in gate:
        pair = start
        for _ in range(d):
            pair = gate[pair]
        if pair == start:
            edges.add(start)
    predicted = {xs for xs in product(domain, repeat=n)
                 if all(p in edges for p in zip(xs, xs[1:]))}
    actual = {xs for xs in product(domain, repeat=n)
              if cube(xs, gate, d) == xs}
    assert actual == predicted
    return actual


def controls():
    pairs = list(product(range(2), repeat=2))
    passed = 0
    for tab in product(pairs, repeat=4):
        gate = dict(zip(pairs, tab))
        if not all(laws(gate)):
            continue
        passed += 1
        for n in range(2, 6):
            for d in (n - 1, n):
                check(gate, n, d)
    print(passed, "of 256 two-state maps meet both laws on their image")

    gate = dict.fromkeys(pairs, (0, 1))
    assert laws(gate) == (False, True)
    assert cube((0, 0, 1), gate, 2) == (0, 0, 1)
    assert gate[gate[0, 0]] != (0, 0)

    gate = {p: p[::-1] for p in pairs}
    assert laws(gate) == (True, False)
    assert all(gate[gate[p]] == p for p in pairs)
    assert cube((0, 0, 1), gate, 2) == (1, 0, 0)

    # A 2-cycle invisible on the fixed set. Incomparable components
    # use the first input twice. On {0, 1} the map sorts the bits.
    f = (0, 1, 3, 2)
    gate = {(x, y): (min(x, y), max(x, y)) if x < 2 and y < 2
            else (f[x], f[x]) for x, y in product(range(4), repeat=2)}
    for n in range(2, 7):
        for d in range(n - 1, n + 2):
            got = check(gate, n, d)
            assert len(got) == n + 1 + 2 * (d % 2 == 0)
    print("3 slots, two passes", sorted(check(gate, 3, 2)))
    print("3 slots, three passes", sorted(check(gate, 3, 3)))

    # Nontransitive, reflexive directed path. Sorting is compatible.
    # Replace a gap of two by the adjacent output (0,1).
    gate = {(x, y): (min(x, y), min(max(x, y), min(x, y) + 1))
            for x, y in product(range(3), repeat=2)}
    for n in range(2, 7):
        check(gate, n, n - 1)

    # Testing the action only at intended answers misses extra solutions.
    f = (0, 1, 0)
    rel = {(x, x) for x in range(3)} | {(0, 1)}
    gate = {(x, y): (min(x, y), max(x, y)) if x < 2 and y < 2
            else (x, x) for x, y in product(range(3), repeat=2)}
    assert all(gate[p] == p for p in rel if max(p) < 2)
    assert cube((2, 2), gate, 1) == (2, 2) and f[2] != 2

    # A uniform interpolation D(t,u,v) would realize both Boolean operations.
    rows = {(t, x, y): (x, y)[t] for t, x, y in product(range(2), repeat=3)
            if x <= y}
    assert all(rows[x, 0, y] == min(x, y) and rows[x, y, 1] == max(x, y)
               for x, y in product(range(2), repeat=2))
    for target in (min, max):
        assert not any(all(pair[i] == target(*pair)
                           for pair in product(range(2), repeat=2)) for i in range(2))
    print("all finite controls passed")


if __name__ == "__main__":
    controls()
