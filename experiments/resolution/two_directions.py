"""Exploratory search for two directed comparisons in a binary tree rule.

0 is the constant q, 1 and 2 are the letters x and y. A pair is a node D.
This searches for candidates only. See notes/resolution/directed-depth.md
for proofs in ordinary lambda calculus that do not assume search coverage.
"""
import argparse
from functools import cache
from itertools import product


@cache
def trees(nodes, alphabet):
    if nodes == 0:
        return list(range(alphabet))
    return [(x, y) for k in range(nodes)
            for x, y in product(trees(k, alphabet), trees(nodes - k - 1, alphabet))]


def pair(x, y):
    return (x, y) if x or y else 0  # D(q,q) = q


def fill(t, x, y):
    if isinstance(t, tuple):
        return pair(fill(t[0], x, y), fill(t[1], x, y))
    return (0, x, y)[t]


@cache
def size(t):
    if not isinstance(t, tuple):
        return 0
    return size(t[0]) + size(t[1]) + 1


def show(t):
    if isinstance(t, tuple):
        return '(' + show(t[0]) + show(t[1]) + ')'
    return '0xy'[t]


@cache
def specializes(t, s):
    """Can replacing some x leaves of t by 0 give s after q normalization?"""
    if s == 0:
        return True
    if not (isinstance(t, tuple) and isinstance(s, tuple)):
        return t == s
    return specializes(t[0], s[0]) and specializes(t[1], s[1])


def steps(rule, t):
    if not isinstance(t, tuple):
        return
    x, y = t
    yield fill(rule, x, y)
    for u in steps(rule, x):
        yield pair(u, y)
    for v in steps(rule, y):
        yield pair(x, v)


def expand(rule, t, depth, width):
    parent = {t: None}
    frontier = [t]
    for _ in range(depth):
        children = []
        for s in frontier:
            for u in steps(rule, s):
                if size(u) <= width and u not in parent:
                    parent[u] = s
                    children.append(u)
        frontier = children
    return parent


def path(parent, t):
    entries = []
    while t is not None:
        entries.append(show(t))
        t = parent[t]
    return '/'.join(reversed(entries))


def coefficients(t, a, b, mod):
    if not isinstance(t, tuple):
        return ((0, 0), (1, 0), (0, 1))[t]
    x, y = coefficients(t[0], a, b, mod)
    u, v = coefficients(t[1], a, b, mod)
    return ((a * x + b * u) % mod, (a * y + b * v) % mod)


def test_weights(rule):
    """Filter by nonzero modular weights distinguishing adjacent formal powers."""
    operators = [(0, 1), (1, 0), (1, 1)]
    for mod in (5, 7, 11, 13, 17, 19):
        for a, b in product(range(1, mod), repeat=2):
            if coefficients(rule, a, b, mod) != (a, b):
                continue
            for f in operators.copy():
                if coefficients(f, a, b, mod)[0] not in (0, 1):
                    yield f, (a, b, mod)
                    operators.remove(f)
            if not operators:
                return


def search(nodes, depth, width):
    count = 0
    for n in range(1, nodes + 1):
        for rule in trees(n, 3):
            if fill(rule, 1, 2) != rule or not {'x', 'y'} <= set(show(rule)):
                continue
            for f, weights in test_weights(rule):
                a = expand(rule, f, depth, width)
                b = expand(rule, fill(f, f, 0), depth, width)
                count += 1
                pos = neg = None
                for t, s in product(a, b):
                    if not pos and specializes(t, s):
                        pos = (t, s)
                    if not neg and specializes(s, t):
                        neg = (s, t)
                    if pos and neg:
                        print('rule', show(rule), 'F', show(f), 'eval', weights, '#', count)
                        print(path(a, pos[0]), '->', path(b, pos[1]))
                        print(path(b, neg[0]), '->', path(a, neg[1]))
                        return
        specializes.cache_clear()
        size.cache_clear()
    print('UNKNOWN after', count, 'filtered candidates')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('nodes', type=int)
    parser.add_argument('depth', type=int)
    parser.add_argument('width', type=int)
    args = parser.parse_args()
    search(args.nodes, args.depth, args.width)
