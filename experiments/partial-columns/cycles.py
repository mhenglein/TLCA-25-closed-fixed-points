"""Finite control for the cycle-breaking assignment of section 7."""
from itertools import permutations, product
import json


def resolve(rows, order):
    # -1,-2 represent the two anchors, -3 a column with no instruction.
    edges = {}
    breaks = set()
    for i in order:
        d, shift = rows[i]
        if d < 0:
            continue
        u = d
        while u in edges:
            u = edges[u]
        if u == i:
            breaks.add(i)
        else:
            edges[i] = d

    def value(i):
        height = 0
        for _ in range(len(rows)):
            if i in breaks:
                return (-1, 0)
            d, shift = rows[i]
            if d == -3:
                return i, height
            if d < 0:
                return d, 0
            height += shift
            i = d
        raise AssertionError("unbroken cycle")

    return tuple(map(value, range(len(rows)))), breaks


def verify(rows, answer, breaks):
    cyclic = set()
    for start in range(len(rows)):
        # Independent check using paths in the original complete graph.
        seen = []
        i = start
        height = 0
        while i not in seen:
            seen.append(i)
            d, shift = rows[i]
            if d < 0:
                expect = (i, height) if d == -3 else (d, 0)
                break
            height += shift
            i = d
        else:
            cycle = frozenset(seen[seen.index(i):])
            cyclic.update(cycle)
            if len(breaks & cycle) != 1:
                raise AssertionError("cycle cut incorrectly")
            expect = (-1, 0)
        if answer[start] != expect:
            raise AssertionError("wrong value")
        d, shift = rows[start]
        if d >= 0:
            j, k = answer[d]
            if answer[start] != (j, k + shift if j >= 0 else 0):
                raise AssertionError("missing edge equation")
    if breaks - cyclic:
        raise AssertionError("extraneous break")


def main():
    n = 3
    options = [(-1, 0), (-2, 0), (-3, 0)] + list(product(range(n), (0, 1, 3)))
    counts = [0]*(n+1)
    for rows in product(options, repeat=n):
        for order in permutations(range(n)):
            answer, breaks = resolve(rows, order)
            verify(rows, answer, breaks)
            counts[len(breaks)] += 1
    print(json.dumps(dict(graphs=len(options)**n, cases=sum(counts),
                          by_break_count=counts), sort_keys=True))


if __name__ == "__main__":
    main()
