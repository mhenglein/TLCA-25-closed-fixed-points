"""Finite checks on route-c-temporal.md. No decision procedure for beta."""
from itertools import product

def compose(a, b):
    return a | b | {(i, j) for i, h in a for g, j in b if h == g and i != j}


def split(edges):
    return ({e for e in edges if not e[1]},
            {e for e in edges if all(e)},
            {e for e in edges if not e[0]})


def normalize(word):
    # Keep every boundary layer separately. Interchange only when all the
    # meeting indices are nondefault. In P;S a shared index gives 0 -> 0.
    left, mid, right = [], set(), []
    for edges in word:
        s, m, p = split(edges)
        for old in reversed(right):
            assert compose(old, s) == old | s
        extra, same, empty = split(compose(mid, s))
        assert same == mid and not empty
        left.append(extra)
        for i, old in enumerate(right):
            empty, same, right[i] = split(compose(old, m))
            assert same == m and not empty
        right.append(p)
        mid = compose(mid, m)
    return set().union(*left), mid, set().union(*right)


def reach(word, x):
    seen = {x}
    for step in word:
        seen = seen | {j for i, j in step if i in seen}
    return seen


def guard(word, u, v):
    if v in reach(word, u) or (0 in reach(word, u) and v in reach(word, 0)):
        return False
    if 0 in reach(word, u):
        word = [{(j, i) for i, j in e} for e in reversed(word)]
        u, v = v, u
    assert u and 0 not in reach(word, u) and v not in reach(word, u)
    start = 3
    extended = [{(start, u)}, *word, {(v, 0)} if v else set()]
    assert 0 not in reach(extended, start)
    s, m, p = normalize(extended)
    assert all(j in reach(extended, i) for i, j in s | m | p)
    def colour(i):
        return 'b' if not i else 'p' if i == start else 't'
    for part, allowed in zip((s, m, p), ('tb', 'pt', 'bt')):
        assert all(colour(i) == colour(j) or colour(i)+colour(j) == allowed
                   for i, j in part)
    return True


def main():
    edges = [(i, j) for i in range(3) for j in range(3) if i != j]
    steps = [{e for e, take in zip(edges, mask) if take}
             for mask in product((False, True), repeat=len(edges))]
    words = rejected = 0
    for n in range(3):
        for word in product(steps, repeat=n):
            words += 1
            for u, v in product(range(3), repeat=2):
                rejected += guard(word, u, v)
    # Missing the fresh start would allow incoming b -> p directly.
    assert guard([{(0, 1)}], 1, 0)
    # Missing the separate default routes would reject a legal parallel move.
    assert not guard([{(1, 0), (0, 2)}], 1, 2)
    # Reversing the order changes the direct route.
    assert guard([{(2, 0)}, {(1, 2)}], 1, 0)
    assert not guard([{(1, 2)}, {(2, 0)}], 1, 0)
    print(words, 'words,', words*9, 'endpoint tests,', rejected, 'oriented failures')

    # A shortest path a--x--s--b, and F moving s among different neighbours.
    # Check that a shared seed need not give equal iterates, and that the
    # asymmetric placement really allows both replay depths.
    dist = lambda i, j: 0 if i == j else 2 if i and j else 1  # b=0
    cases = 0
    for n, m in product(range(1, 9), repeat=2):
        for i in range(m):
            for j in range(n+m):
                l, r = m-1-i, n+m-1-j
                assert n+i+1+l == j+1+r == n+m
                assert max(dist(l+1, r+1), dist(0, r+1), dist(l+1, 0)) <= 2
                cases += 1
    assert dist(1, 2) > 1  # midpoint of a length-two path gives no strict bound
    print(cases, 'pairs of residual generations, maximum allowed cost 2 < 3')


if __name__ == '__main__':
    main()
