"""Finite controls for route-c-forks.md. No beta oracle."""
from itertools import product

from absorption import closure, compose, powers


def sort_and_peel(signs):
    # Distinct labels record the inputs allocated to each link.
    steps = list(enumerate(signs))
    inv = sum(1 for i, s in steps for j, t in steps if i < j and s and not t)
    while True:
        for j in range(1, len(steps)):
            if steps[j-1][1] and not steps[j][1]:
                steps[j-1], steps[j] = steps[j], steps[j-1]
                inv -= 1
                break
        else:
            break
    assert inv == 0
    left = [i for i, s in reversed(steps) if not s]
    right = [i for i, s in steps if s]
    assert left == [i for i in reversed(range(len(signs))) if not signs[i]]
    assert right == [i for i, s in enumerate(signs) if s]
    live = set(range(len(signs)))
    for side in (left, right):
        while side:
            live.remove(side.pop())
            assert live == set(left + right)
    assert not live


def graph_tests():
    count = 0
    for n in range(1, 5):
        dom = range(n)
        pairs = list(product(dom, repeat=2))
        for flags in product((0, 1), repeat=n*(n-1)):
            choices = iter(flags)
            r = {(x, y) for x, y in pairs if x == y or next(choices)}
            if any(not any((y, t) in r and (z, t) in r for t in dom)
                   for x, y in r for v, z in r if x == v):
                continue
            theta = closure(n, r | {(y, x) for x, y in r})
            p = powers(n, r)
            count += 1
            und = powers(n, r | {(y, x) for x, y in r})
            for k in range(1, n):
                join = compose(p[k], {(y, x) for x, y in p[k]})
                assert und[k] <= join <= theta
                assert (compose(theta, p[k]) == p[k]) == (p[k] == theta)
    assert count == 2880
    print("reflexive diamond graphs:", count)


def controls():
    # One-way absorption plus a common successor does not give a fork.
    r = {(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)}
    c = {(0, 2), (1, 2)}
    assert compose(c, r) <= r
    assert (0, 1) in closure(3, c | {(y, x) for x, y in c})
    assert not any((z, 0) in r and (z, 1) in r for z in range(3))
    # Even with a common predecessor for every pair, a further
    # prescribed suffix need not survive in an abstract graph.
    r = {(i, i) for i in range(3)} | {(0, 1), (1, 2), (1, 0)}
    assert all(any((p, x) in r and (p, y) in r for p in range(3))
               for x, y in product(range(3), repeat=2))

    def h(x, y):
        return int(x != y)

    assert all((h(x, y), h(u, v)) in r for x, u in r for y, v in r)
    assert (h(0, 1), 2) in r and all((h(t, t), 2) not in r for t in range(3))
    # Diameter two plus the diamond need not give common radius one.
    rows = [{0, 1, 2}, {0, 1, 3}, {1, 2}, {0, 3}]
    assert all(rows[x] & rows[y] for row in rows for x, y in product(row, repeat=2))
    assert all(set.union(*(rows[y] for y in row)) == set(range(4)) for row in rows)
    assert not rows[2] & rows[3]
    print("fork, suffix and diameter controls passed")


if __name__ == "__main__":
    for length in range(13):
        for word in product((False, True), repeat=length):
            sort_and_peel(word)
    print("labelled zigzags:", 2**13-1)
    graph_tests()
    controls()
