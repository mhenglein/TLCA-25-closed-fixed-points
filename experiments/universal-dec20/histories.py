"""Finite checks for §§17–19. Python 3.12, one process.

The finite tables below check the order argument. They are not lambda models.
All names are visible by stage three in the redirect test.
"""
from collections import Counter, deque
from itertools import product

stats = Counter()


def reachable(edges, start):
    result, todo = {start}, deque([start])
    while todo:
        x = todo.popleft()
        for i, j in edges:
            if x == i and j not in result:
                result.add(j)
                todo.append(j)
    return result


def cuts():
    """For every small graph compare paths from each leaf to cut witnesses."""
    n = 4
    subsets = [{x for x in range(n) if mask & (1 << x)}
               for mask in range(1 << n)]
    arcs = [(i, j) for i in range(n) for j in range(n) if i != j]
    preorders = set()
    for flags in product((False, True), repeat=len(arcs)):
        edges = {arc for arc, add in zip(arcs, flags) if add}
        reach = [reachable(edges, i) for i in range(n)]
        preorders.add(tuple(map(frozenset, reach)))
        valid = [s for s in subsets if all(i not in s or j in s for i, j in edges)]
        for left, right in product(subsets, repeat=2):
            passes = all(reach[i] & right for i in left)
            fails = any(left & s and not right & s for s in valid)
            assert passes != fails
            stats["passes" if passes else "fails"] += 1
    stats["preorders4"] = len(preorders)
    assert 0 not in reachable([(0, 1)], 1)   # swap fails only in this direction
    assert 2 in reachable([(0, 1), (1, 2)], 0)  # a direct arc need not occur


def tables(n, k):
    """No assumptions about unary sections when checking directed paths."""
    rows = tuple(product(range(n), repeat=k))
    tests = []
    for i, left in enumerate(rows):
        for j, right in enumerate(rows):
            if i < j:
                arcs = list(zip(left, right))
                tests.append((i, j, [reachable(arcs, x) for x in range(n)]))
    good = set()
    for values in product(range(n), repeat=len(rows)):
        if all(values[j] in paths[values[i]] for i, j, paths in tests):
            good.add(values)
    elementary = {(i,) * len(rows) for i in range(n)}
    elementary.update(zip(*rows))
    assert elementary <= good
    if n >= 3 or k == 1:
        assert good == elementary
    else:
        # On two labels the directed test is exactly monotonicity.
        monotone = set()
        ordered = [(i, j) for i, l in enumerate(rows) for j, r in enumerate(rows)
                   if all(x <= y for x, y in zip(l, r))]
        for values in product(range(n), repeat=len(rows)):
            if all(values[i] <= values[j] for i, j in ordered):
                monotone.add(values)
        assert good == monotone
        assert tuple(map(min, rows)) in good - elementary
    stats[f"functions_{n}_{k}"] = (n ** len(rows), len(good))


def orders():
    """All gates on a,b,p with the prescribed axes and the given order."""
    a, b, p = range(3)

    def le(x, y):
        return x == y or y == p

    pairs = tuple(product(range(3), repeat=2))
    axes = {(a, b): a, (b, a): a, (b, b): b}
    unknown = [xy for xy in pairs if xy not in axes]
    constraints = [(x, y) for x, y in product(pairs, repeat=2)
                   if all(le(i, j) for i, j in zip(x, y))]
    for values in product(range(3), repeat=len(unknown)):
        m = axes | dict(zip(unknown, values))
        if all(le(m[x], m[y]) for x, y in constraints):
            stats[f"gate_aa_{m[a, a]}"] += 1
            for x, y in product((b, p), repeat=2):
                assert m[x, y] == (p if p in (x, y) else b)
            if m[a, a] == b:
                # The two-point assignment test alone loses this repeated leaf.
                assert all(m[t, t] == b for t in (a, b)) and m[p, p] != b
    assert all(stats[f"gate_aa_{i}"] for i in range(3))

    # Dropping the mark at the second leaf would be unsound.
    first = {xy: xy[0] for xy in pairs}
    assert all(le(first[x], first[y]) for x, y in constraints)
    assert first[b, p] == b and first[b, a] != a


def schedule():
    """Trace the actual successor slots, using a fresh handle per stage."""
    n = 4
    arrows = [(i, j) for i in range(n) for j in range(i)]
    for chain in product(arrows, repeat=3):
        steps, edges = [], []
        for stage in range(7):
            if stage > 3:
                i, j = chain[stage - 4]
                edges.extend([(i, j), (j, i)])
            groups = [min(reachable(edges, e)) for e in range(n)]
            roots = sorted(set(groups))
            for bits in product((False, True), repeat=len(roots)):
                cut = dict(zip(roots, bits))
                for start in range(stage + 1):
                    for name in range(n):
                        cursor = name
                        word = []
                        for j in range(start, stage):
                            cursor = steps[j][cursor]
                            word.append(j)
                        assert groups[cursor] == groups[name]
                        value = tuple(word) if cut[groups[cursor]] else None
                        expected = tuple(range(start, stage)) if cut[groups[name]] else None
                        assert value == expected
                        stats["slot_replies"] += 1
            steps.append(groups)

    # The name 3 can enter 2's group and be sent on to 1 only at the last slot.
    # Ignoring earlier redirects at the response stage assigns different labels.
    moves = [[0, 1, 2, 2], [0, 1, 1, 1]]
    assert moves[1][moves[0][3]] == 1
    assert moves[1][moves[0][3]] != moves[0][3]
    # The certificate must use the same input level at each generating edge.
    assert tuple(range(1, 3)) != tuple(range(2, 3))


def three_arrows():
    """All comparable triples, four conditional programs and a projection."""
    low, a, w, b, high = range(5)
    vertices = range(5)
    arrows = {(x, y) for x in vertices for y in vertices if x <= y and (x, y) != (a, b)}
    assert (a, w) in arrows and (w, b) in arrows and (a, b) not in arrows

    def gate(x, y):
        if low in (x, y):
            return low
        if high in (x, y):
            return high
        return min(x, y)

    for x in vertices:
        assert gate(b, x) == x == gate(x, b)
    for (x, u), (y, v) in product(arrows, repeat=2):
        assert (gate(x, y), gate(u, v)) in arrows
        stats["unit_arrows"] += 1
    for t in vertices:
        left, right = (a, b, t), (t, t, b)

        def c(x):
            if t == b:
                return x[0]
            if x == left:
                return a
            if x == right:
                return b
            if any(all(r <= s for r, s in zip(probe, x)) for probe in (left, right)):
                return high
            return low

        assert (c(left), c(right)) == (a, b)
        for edges in product(arrows, repeat=3):
            x, y = zip(*edges)
            assert (c(x), c(y)) in arrows
            stats["ternary_arrows"] += 1


def returns():
    """Two independent assignment comparisons, including premise omissions.

    Base and actual are candidate bits on the pairs being compared.
    The bit on the choice pair is always zero.
    The two flags say when the comparisons are enforced.
    """
    for first, second in product([False, True], repeat=2):
        bits = []
        for base, actual in product([0, 1], repeat=2):
            if first and base != actual:
                continue
            if second and actual != 0:
                continue
            bits.append(base)
        assert (1 in bits) == (not (first and second))
        stats["label_patterns"] += len(bits)
    # For (67) the two endpoints forced by constant replies disagree
    # independently of what the gate does on the unused fourth corner.
    for aa in range(3):
        m = {(0, 0): aa, (0, 1): 0, (1, 0): 0, (1, 1): 1}
        assert m[0, 1] != 1
        stats["constant_replies"] += 1


if __name__ == "__main__":
    cuts()
    for size, arity in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2)]:
        tables(size, arity)
    orders()
    schedule()
    three_arrows()
    returns()
    print(dict(sorted(stats.items())))
