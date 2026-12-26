"""Finite controls for notes/resolution/fixed-choices.md. No random inputs.

Enumerate matching intervals from the two ordered lists, independently
replay all nonempty sets of paired changes, and inspect *every* cut.
A second test solves the pending-frame equation directly on small graphs.
These finite objects need not be realizable by lambda terms.
"""

from collections import Counter
from itertools import combinations


def subsets(items, *, empty=True):
    for k in range(0 if empty else 1, len(items) + 1):
        yield from combinations(items, k)


def intervals(pairs):
    """Closed intervals of events. Cut i is immediately before event i."""
    parts = []
    for i, j in pairs:
        assert i != j
        lo, hi = sorted((i, j))
        if not parts or parts[-1][1] < lo:
            parts.append((lo, hi, i < j))
        else:
            start, end, right = parts.pop()
            assert right == (i < j)
            parts.append((start, max(end, hi), right))
    return parts


def replay(n, jumps):
    bits = [0]
    for i in range(n):
        bits.append(bits[-1] ^ int(i in jumps))
    return bits


def ordered(n, counts):
    for width in range(1, n):
        lists = list(combinations(range(n), width))
        for left in lists:
            for right in lists:
                pairs = tuple(zip(left, right))
                if any(i == j for i, j in pairs):
                    continue
                counts["matchings"] += 1
                parts = intervals(pairs)
                for changes in subsets(pairs, empty=False):
                    f = replay(n, {i for i, _ in changes})
                    g = replay(n, {j for _, j in changes})
                    if any(y > x for x, y in zip(f, g)):
                        continue
                    counts["nested"] += 1
                    assert all(f[i:i+2] == g[j:j+2] for i, j in pairs)
                    for lo, hi, forward in parts:
                        # Both cuts delimit a whole component. A pair
                        # of internal cut times need not be aligned.
                        if f[lo] != f[hi+1]:
                            assert forward == (f[lo] == 0)
                        assert f[lo] == g[lo] and f[hi+1] == g[hi+1]
                        start, end = (lo, hi+1) if forward else (hi+1, lo)
                        for t in range(lo+1, hi+1):
                            counts["interiors"] += 1
                            assert f[start] <= g[t] <= f[t] <= g[end]
                            counts["retained"] += f[start]


def pending(n, counts):
    # All directed graphs on a fixed order with edges going forward.
    possible = tuple(combinations(range(n), 2))
    for edges in subsets(possible):
        succ = [set() for _ in range(n)]
        for i, j in edges:
            succ[i].add(j)
        reach = [{i} for i in range(n)]
        for i in reversed(range(n)):
            for j in succ[i]:
                reach[i].update(reach[j])
        history = []
        for t in range(n+1):
            bits = [0] * n
            for i in reversed(range(t)):
                bits[i] = 1 - sum(bits[j] for j in succ[i])
            history.append(bits)
        if any(b not in (0, 1) for row in history for b in row):
            continue
        counts["graphs"] += 1
        for s, t in combinations(range(n+1), 2):
            for i in range(n):
                if history[s][i] != history[t][i]:
                    counts["changes"] += 1
                    assert any(s <= k < t for k in reach[i])


def controls():
    # A rightward pair of events 0 -> 1. Without nesting the earlier
    # bit can already have fallen at cut 1. Without pairing both can
    # have fallen by cut 2 despite nesting.
    f, g = (1, 0, 0), (1, 1, 0)
    assert f[:2] == g[1:] and not f[1] and g[1]
    f, g = (1, 1, 0), (1, 0, 0)
    assert all(y <= x for x, y in zip(f, g))
    assert f[:2] != g[1:] and not g[1]

    # A subinterval can cut across several pairs. At cuts 3 and 6
    # both bits move from 1 to 0 despite the pair 3 -> 5. This
    # subinterval omits the mate of the first G loss.
    f = replay(9, set(range(7)))
    g = replay(9, set(range(2, 9)))
    assert all(y <= x for x, y in zip(f, g))
    assert f[3] == g[3] == 1 and f[6] == g[6] == 0
    assert f[3:5] == g[5:7] and f[1:3] == g[3:5]

    # I (I I), with I the identity. Empty stack at entry. Each leading
    # identity pushes its operand, binds it, then looks it up. Reducing
    # opposite redexes gives the same I I with different surviving calls.
    def identities(k):
        actions = []
        selected = []
        for owner in range(k):
            actions.extend([("push", owner), ("pop", owner), ("use", owner)])
            selected.append(len(actions) - 1)
        return actions, selected

    events, uses = identities(2)
    assert [kind for kind, _ in identities(1)[0]] == [
        kind for kind, owner in events if owner == 0
    ] == [kind for kind, owner in events if owner == 1]
    births = [i for i, (kind, _) in enumerate(events) if kind == "push"]
    assert births[0] < uses[0] < births[1] < uses[1]


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    controls()
    counts = Counter()
    for n in range(2, 10):
        ordered(n, counts)
    for n in range(1, 6):
        pending(n, counts)
    print(dict(counts))


if __name__ == "__main__":
    main()
