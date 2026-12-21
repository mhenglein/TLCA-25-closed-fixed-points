"""Finite controls for route-c-settlement.md. No decision procedure for beta."""
from itertools import product

import beta
import reference


def test_wrapper():
    delta = beta.parse("λx.x x")
    omega = delta, delta
    identity = beta.parse("λx.x")
    for steps in beta.steps, reference.steps:
        for arg in (identity, omega, (identity, identity), ((identity, omega),)):
            wrapped = omega, arg
            expected = [((0,), wrapped)] + [
                ((1,) + path, (omega, value)) for path, value in steps(arg)
            ]
            assert sorted(steps(wrapped)) == sorted(expected)
        assert ((), (identity, identity)) in list(steps((delta, identity)))
    print("wrapper paths agree in both reducers")


def partitions(size):
    if size == 1:
        yield (0,)
        return
    for p in partitions(size - 1):
        for j in range(max(p) + 2):
            yield p + (j,)


def components(inputs, guesses, unbounded=False):
    # First quotient packet fields by the given equalities, then add links.
    edges = {}
    for i, t in enumerate(inputs):
        row = (1, i)
        for node in [(0, guesses[i])] + [
            (2, -1 if unbounded else n, t) for n in range(i, len(inputs))
        ]:
            edges.setdefault(row, set()).add(node)
            edges.setdefault(node, set()).add(row)
    comp = {}
    for v in edges:
        if v in comp:
            continue
        todo = [v]
        while todo:
            u = todo.pop()
            if u not in comp:
                comp[u] = v
                todo.extend(edges[u])
    return comp


def test_graphs():
    checked = spurious = 0
    for size in range(1, 6):
        parts = list(partitions(size))
        for p, q in product(parts, repeat=2):
            comp = components(p, q)
            if any((comp[1, i] == comp[1, j]) != (q[i] == q[j])
                   for i in range(size) for j in range(i)):
                continue
            checked += 1
            if p != q:
                spurious += 1
                continue
            assert len({comp[0, j] for j in set(q)}) == len(set(q))
            for n in range(size):
                for i in range(size):
                    hit = comp.get((2, n, p[i]))
                    if p[i] in p[:n + 1]:
                        assert hit == comp[1, i]
                    else:
                        assert hit is None
            # Losing the row number would let a single table read everything.
            full = components(p, q, True)
            assert all(full[2, -1, t] == full[1, i] for i, t in enumerate(p))
    assert spurious > 0  # Kernel equations alone do not prove separation.
    print("consistent graphs", checked, "spurious mergers", spurious)


def test_cover():
    # A finite analogue of avoiding every non-universal c.e. predicate.
    # At a generic input outside constant values, a positive slot is necessary.
    cases = 0
    for targets in product(range(3), repeat=3):
        for slots in product(range(3), repeat=3):
            # Two positive positions and one fixed negative level token.
            if any(sorted(slots[:2]) != sorted((target, slots[2]))
                   for target in targets):
                continue
            assert len(set(targets)) == 1
            cases += 1
    # Mere pointwise coverage need not give a single slot on finite sets.
    assert all(any(i == j for j in range(3)) for i in range(3))
    assert not any(all(i == j for i in range(3)) for j in range(3))
    print("constant-slot balances", cases)


def test_product():
    # Simulate the pair operator with a transient coordinate and two fixed values.
    f = (0, 1, 0)
    pairs = list(product(range(2), range(3)))
    g = {(u, v): (u, f[v]) for u, v in pairs}
    fixed = {x for x in pairs if g[x] == x}
    assert fixed == set(product(range(2), range(2)))
    anchors = ((0, 0), (1, 1))
    count = 0
    for answers in product(range(2), repeat=len(pairs)):
        y = dict(zip(pairs, answers))
        if any(y[a] != a[1] for a in anchors):
            continue
        count += 1
        # The path goes through (1,0) and each segment starts at a tested zero.
        assert y[0, 0] != y[1, 0] or y[1, 0] != y[1, 1]
    assert count == 16
    print("pinned tables requiring a varying slice", count)


if __name__ == "__main__":
    test_wrapper()
    test_graphs()
    test_cover()
    test_product()
