"""Finite controls for route-c-product-tests.md. Python 3, no dependencies."""
from itertools import combinations, product


# None denotes the absorber. A tuple records the multiplicity of each letter.
def support(w):
    return {i for i, n in enumerate(w) if n}


def normal(w, clauses):
    if w is None:
        return None
    active = support(w)
    covered = set()
    while True:
        before = len(active)
        for a, b in clauses:
            if any(v is not None and support(v) <= active for v in (a, b)):
                if a is None or b is None:
                    return None
                covered.update(support(a), support(b))
                active.update(covered)
        if len(active) == before:
            return frozenset(active), tuple(0 if i in covered else n
                                            for i, n in enumerate(w))


def value(w, xs):
    if w is None or any(n and x is None for n, x in zip(w, xs)):
        return None
    return sum(n * x for n, x in zip(w, xs) if x is not None)


def same_partition(left, right):
    for keys, values in ((left, right), (right, left)):
        seen = {}
        for k, v in zip(keys, values):
            assert seen.setdefault(k, v) == v


def compare(repeated):
    # Test every pair of conclusions together, using their evaluation vectors.
    words = [None, *product(range(4), repeat=3)]
    inputs = list(product((None, 0, 1, 2), repeat=3))
    table = {w: [value(w, xs) for xs in inputs] for w in words}
    rows = [None, *product(range(2), repeat=3)]
    if repeated:
        rows.extend([(2, 0, 0), (0, 2, 1), (2, 2, 2)])
    clauses = [(a, b) for i, a in enumerate(rows) for b in rows[i:]]
    ok = {(a, b): {i for i, (x, y) in enumerate(zip(table[a], table[b]))
                   if x == y and x in (None, 0)} for a, b in clauses}
    total = 0
    for size in range(3):
        for system in combinations(clauses, size):
            valid = set(range(len(inputs))).intersection(*(ok[c] for c in system))
            same_partition([normal(w, system) for w in words],
                           [tuple(table[w][i] for i in valid) for w in words])
            total += 1
    print(len(words), "conclusions,", total, "systems, repeated =", repeated)


def falsify():
    # t^2 = 0 in the monoid 1,t,0 with addition of exponents capped at 2.
    # A premise fixing t^2 does not fix t at time zero.
    square = lambda x: min(2, 2*x)
    assert square(2) == 2 and square(1) != 1 and square(square(1)) == square(1)
    # Dropping subgroup triviality fails even for two squarefree premises.
    # In a cyclic group of order 3 take x=y=g, z=g^-1. xz=yz=1.
    x, y, z = 1, 1, 2
    assert (x+z) % 3 == (y+z) % 3 == 0
    assert all((2**i * (x+y+z)) % 3 != 0 for i in range(10))
    # A fixed product and fixed left factor cannot justify cancellation.
    assert value((1, 1), (None, 1)) is None and value((0, 1), (None, 1)) == 1
    print("three failed shortcuts confirmed")


if __name__ == "__main__":
    falsify()
    compare(False)
    compare(True)
