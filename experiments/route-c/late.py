"""Late splits in the abstract price tree and the repeated-section bound."""
from itertools import product

from itinerary import Routes


def children(k):
    """Sample completions only. The quantifier over all tails is in the note."""
    tree = Routes(k)
    x, p = (0, "X"), (0, "P")
    prefix = tree.word * 6
    assert len(prefix) == tree.d
    cheapest = tree.d + k
    heads = "1234"
    suffixes = ["".join(u) + tree.jump for u in product("01234", repeat=3)]
    suffixes += [tree.jump, "3" + "0"*tree.m, "4" + "0"*tree.m]
    left, right = {}, {}
    for letter in heads:
        tails = suffixes + (["0"*tree.m] if letter in "134" else [])
        left[letter] = min(tree.depth(p, letter + tail) for tail in tails)
        right[letter] = min(tree.depth(x, prefix + letter + tail) for tail in tails)
    cheap_p = {c for c in heads if left[c] <= cheapest}
    cheap_x = {c for c in heads if right[c] <= len(prefix) + cheapest}
    assert cheap_p == set("134") and cheap_x == set("34")
    print(f"k={k}: sampled cheap children at P=134, after six W at X=34")


def windows(b, ell, start, end):
    # Start after the common prefix has reached d+b. At the boundary
    # i the spare agreement is at least b+(i-start)*ell.
    first = start
    while first < end:
        count = min(end - first, 1 + (first - start)*ell // b)
        yield first, first + count
        first += count


def check_windows():
    # Compare the greedy cover with exhaustive shortest paths over
    # the integer intervals. Use the worst permitted initial agreement.
    cases = 0
    for b, ell, start in product(range(1, 15), range(1, 9), (0, 3)):
        costs = {start: 0}
        for end in range(start + 1, start + 85):
            costs[end] = 1 + min(costs[i] for i in range(start, end)
                                 if (end-i)*b <= b + (i-start)*ell)
            cover = list(windows(b, ell, start, end))
            pos = start
            for i, j in cover:
                assert i == pos and i < j and (j-i)*b <= b + (i-start)*ell
                pos = j
            assert pos == end and len(cover) == costs[end]
            cases += 1
    print(cases, "window covers checked against shortest paths")
    # The interval restriction alone does not imply bounded error.
    # Take b=ell=1 and j=d+1 initially. Then m <= i+1 and
    # floor(log2(i+m+1)) - floor(log2(i+1)) is at most one.
    def excess(i):
        return 3*((i+1).bit_length()-1)
    for i in range(1024):
        assert all(0 <= excess(i+m)-excess(i) <= 3 for m in range(1, i+2))
    assert excess(2**40 - 1) == 120
    print("logarithmic excess passes all 524800 admissible intervals through start 1023")


if __name__ == "__main__":
    for size in (2, 3, 21, 22, 48):
        children(size)
    check_windows()
