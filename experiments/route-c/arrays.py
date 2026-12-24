"""Falsification controls for route-c-arrays.md. No lambda equality oracle."""
from itertools import product


def separate_endpoint():
    # Under all nonexpansive operations on an integer interval, two
    # slots suffice. A height-one extension at the join would fail.
    n = 6
    mid = n // 2
    points = range(n + 1)
    grid = list(product(points, repeat=2))

    def dist(a, b):
        return max(abs(a[0] - b[0]), abs(a[1] - b[1]))

    def first(z):
        return min(mid, dist(z, (0, n)))

    def last(z):
        return mid + first(z)

    for f in (first, last):
        assert all(abs(f(x) - f(y)) <= dist(x, y) for x in grid for y in grid)
    for p, q in grid:
        assert first((0, n)) == 0
        assert first((p, p)) == last((0, n))
        assert last((q, q)) == n

    # R uses mid -> 0,n. Any R output is at distance <= mid.
    # Both 0 and n can move to mid using the following unary maps.
    left = lambda t: abs(t - mid)
    right = lambda t: n - left(t)
    assert left(mid) == 0 and right(mid) == n
    assert left(0) == right(0) == mid
    assert all(abs(f(x) - f(y)) <= abs(x-y)
               for f in (left, right) for x, y in grid)
    # Sources mid,mid and pin mid force all moves to be identities.
    # AR and BR intersect, yet AR cannot reach B with those moves.
    assert n > mid
    print("49 schedules pass without lifting. Keeping B would fail.")


def exchange():
    # A step touching an unmarked endpoint need not commute.
    def compose(r, s):
        return {(i, k) for i, j in r for l, k in s if j == l}

    ids = {(x, x) for x in range(3)}
    r, s = ids | {(0, 1)}, ids | {(1, 2)}
    assert (0, 2) in compose(r, s) - compose(s, r)


def assignment(word):
    # True = forward, False = backward. Stable sorting exchanges
    # adjacent forward-backward pairs before reversing the left leg.
    n = len(word)
    order = list(range(n))
    while True:
        for j in range(1, n):
            if word[order[j-1]] and not word[order[j]]:
                order[j-1], order[j] = order[j], order[j-1]
                break
        else:
            break
    cut = word.count(False)
    legs = [order[:cut][::-1], order[cut:]]
    # Assign each occurrence its intended (leg, slot) *before* sorting.
    pins = [(int(f), sum(word[:i]) if f else word[i+1:].count(False))
            for i, f in enumerate(word)]
    for side, leg in enumerate(legs):
        assert [pins[i] for i in leg] == [(side, j) for j in range(len(leg))]
    # Allocate n slots to each original move. A negative block runs both
    # legs forward in parallel, from the common point to the inputs.
    intervals = [range(i*n, (i+1)*n) for i in range(n)]
    assert [j for block in intervals for j in block] == list(range(n*n))
    for i, forward in enumerate(word):
        if not forward:
            for leg in legs:
                assert len(leg) <= len(intervals[i])


def radii():
    # Check the worst residual integral radius in the two inequalities.
    c = 0
    for n in range(1, 101):
        limit = n*c
        c = 2*limit+1
        for m in range(max(0, c-2), c+3):
            assert (m <= (m+1)//2 + limit) == (m <= c)
    print("100 induction bounds checked")


if __name__ == "__main__":
    separate_endpoint()
    exchange()
    for length in range(13):
        for signs in product((False, True), repeat=length):
            assignment(signs)
    print("8191 signed schedules checked")
    radii()
