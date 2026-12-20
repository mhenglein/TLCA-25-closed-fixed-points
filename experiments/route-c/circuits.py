"""Exhaust finite pair circuits. This checks set operations, not lambda models."""

from collections import Counter
from itertools import product


def components(net):
    """Return residual colours, checking the ordered-child invariant."""
    n = len(net)
    cls = list(range(n)) + [n, n]  # a,b have the same colour
    while True:
        rows = {}
        for i, (_, u, v) in enumerate(net):
            p = cls[u], cls[v]
            assert rows.setdefault(cls[i], p) == p
        assert rows.get(n, (n, n)) == (n, n)
        by_inputs = {}
        for c, pair in rows.items():
            if c == n:
                continue
            if pair in ((n, n), (c, c)):
                if pair == (c, c):
                    for op in (0, 1):
                        assert sum(cls[i] == c and k == op and (u, v)[op] == i
                                   for i, (k, u, v) in enumerate(net)) <= 1
                target = n
                break
            target = by_inputs.setdefault(pair, c)
            if c != target:
                break
        else:
            # Each residual class gets its own fresh element.
            assert len(set(rows.values())) == len(rows)
            return cls
        cls = [target if x == c else x for x in cls]


def bit_solutions(net):
    for bits in product(range(2), repeat=len(net)):
        val = bits + (0, 1)
        if all(bits[i] == (val[v] if op else val[u] & val[v])
               for i, (op, u, v) in enumerate(net)):
            yield val


def cyclic(graph, i):
    todo = list(graph[i])
    seen = set()
    while todo:
        j = todo.pop()
        if j == i:
            return True
        if j < len(graph) and j not in seen:
            seen.add(j)
            todo.extend(graph[j])
    return False


def height(net, bits, levels):
    """One coordinate, cap equal to number of gates, constants at zero."""
    vals = levels + (0, 0)
    return tuple((len(net) if vals[u] or vals[v] else 0)
                 if bits[u] > bits[v] else max(0, vals[(u, v)[op]] - 1)
                 for op, u, v in net)


def classify(net):
    n = len(net)
    if any(c != n for c in components(net)):
        return "colour"
    wires = [((u, v)[op],) for op, u, v in net]
    if any(wires[i] != (i,) and cyclic(wires, i) for i in range(n)):
        return "phase"
    roots = [i for i in range(n) if wires[i] == (i,)]
    projections = set()
    count = 0
    for bits in bit_solutions(net):
        graph = [(u, v) if bits[u] > bits[v] else wires[i]
                 for i, (_, u, v) in enumerate(net)]
        cycle = any(len(g) == 2 and cyclic(graph, i) for i, g in enumerate(graph))
        # Independently compute the greatest fixed height by iteration.
        high = (n,) * n
        while high != (new := height(net, bits, high)):
            assert all(x >= y for x, y in zip(high, new))
            high = new
        assert cycle == any(high)
        if cycle:
            return "height"
        projections.add(tuple(bits[i] for i in roots))
        count += 1
    assert count == len(projections) > 0
    rest = count
    for p in (2, 3):
        while rest % p == 0:
            rest //= p
    assert rest == 1
    return count


def finite_laws():
    # A finite slice with nontrivial phase, colours and height.
    states = list(product(range(2), range(3), range(3), range(2)))
    flip = (0, 2, 1)
    def related(x, y):
        return x[0] <= y[0] and x[1] == y[1]

    def gate(x, y):
        c = flip[x[1]] if x[1] == y[1] else 0
        h = int(x[0] > y[0] and (x[3] or y[3]))
        return ((min(x[0], y[0]), c, flip[x[2]], h),
                (y[0], c, flip[y[2]], h))

    edges = [(x, y) for x, y in product(states, repeat=2) if related(x, y)]
    table = {(x, y): gate(x, y) for x, y in product(states, repeat=2)}
    assert all(related(*p) for p in table.values())
    fixed = {p for p in table if table[p] == p}
    a, b = (0, 0, 0, 0), (1, 0, 0, 0)
    assert fixed == {(a, a), (a, b), (b, b)}
    for (x, y), (u, v) in product(edges, repeat=2):
        assert all(related(*q) for q in zip(table[x, u], table[y, v]))
        if y == u:
            assert table[x, y][1] == table[u, v][0]
    print("square, overlap, range and exact fixed pairs on", len(states), "states")


if __name__ == "__main__":
    finite_laws()
    for size in (1, 2, 3):
        nodes = list(product(range(2), range(size + 2), range(size + 2)))
        stats = Counter(classify(net) for net in product(nodes, repeat=size))
        print(size, "gates", stats.total(), dict(stats))
    # Shift-register circuits with three bits of history and all output choices.
    stats = Counter()
    for mask in range(256):
        net = [((mask >> i) & 1, (2*i) % 8, (2*i+1) % 8) for i in range(8)]
        stats[classify(net)] += 1
    print("three-bit shift circuits", stats.total(), dict(stats))
