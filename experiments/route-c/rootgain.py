"""Try to defeat the one-axis test by moving the b contribution to a sibling."""
from itertools import permutations, product

A, B, C, RAY = range(4)
FIXED = (A, B, C)
ALL = (*FIXED, RAY)


def layers():
    # After cancelling each remaining power, track
    # (baseline root, changed root, b acquired off-path, b lost off-path).
    # All ancestors and the *direct* children at the two roots are
    # closed classes, with the nonfixed full ray represented by RAY.
    tables = set()
    for old in FIXED:
        for new in ALL:
            for n in range(4):
                for offsets in product(FIXED, repeat=n):
                    left = (old, *offsets)
                    right = (new, *offsets)
                    # All orders, including choices of the distinguished child.
                    for children in set(permutations(left)):
                        for others in set(permutations(right)):
                            gain = any(x != B and y == B for x, y in zip(children[1:], others[1:]))
                            loss = any(x == B and y != B for x, y in zip(children[1:], others[1:]))
                            tables.add((old, new, children[0], others[0], gain, loss))
    return tables


def test():
    tables = layers()
    states = {(A, w, w, False, False) for w in ALL}
    visits = 0
    controls = set()
    for depth in range(1, 10):
        states = {(u, v, w, gain or g, loss or l)
                  for x, y, w, gain, loss in states
                  for i, j, u, v, g, l in tables if x == i and y == j}
        for old, new, w, gain, loss in states:
            if old != B:
                continue
            visits += 1
            if new != B or w == B:
                assert gain
            if not gain:
                assert not loss
            if new != B and w == A:
                controls.add(depth)
        assert any(old == B and new == B and w == RAY and not gain
                   for old, new, w, gain, loss in states)
    assert controls == set(range(1, 10))
    print(len(tables), "one-layer cases,", visits, "end states through depth 9")
    # Two positions can trade roles at depth 1. Without the assignment
    # the off-path a can become b and hide the lost terminal b.
    assert (A, A, B, A, True, False) in tables
    # Protecting only b admits other changes.
    assert (A, C, B, B, False, False) in tables


def periodic():
    # 3 and 4 cycle. 5 represents any point on a two-sided aperiodic orbit.
    # The assignment identifies b with the cycle. Test both choices
    # for whether the entire aperiodic orbit also belongs to this class.
    pred = (A, B, C, 4, 3, 5)
    score = (0, 1, 0, 1, 1, 0)
    for same in (0, 1):
        gamma = (0, 1, 2, 1, 1, same)
        transitions = set()
        for x, y, i, j in product(range(5), range(6), range(5), range(5)):
            for left in set(permutations((pred[x], i, j))):
                for right in set(permutations((pred[y], i, j))):
                    off = list(zip(left[1:], right[1:]))
                    if not all(gamma[u] == gamma[v] for u, v in off):
                        continue
                    assert all(score[u] >= score[v] for u, v in off)
                    assert score[y] - score[x] <= score[right[0]] - score[left[0]]
                    transitions.add((x, y, left[0], right[0]))
        states = {(A, w, w) for w in range(6)}
        for _ in range(9):
            states = {(u, v, w) for x, y, w in states
                      for i, j, u, v in transitions if (x, y) == (i, j)}
            hits = [(v, w) for u, v, w in states if u == B]
            assert hits and all(score[v] == 1 and score[w] == 0 for v, w in hits)
            assert any(v in (3, 4) for v, _ in hits)
        print(len(transitions), "transitions with a proper cycle, ray assignment", same)


def selection():
    # Enumerate arbitrary directed graphs on the non-b fixed points.
    # Closure models composition. A vertex need not reach back if the
    # original starting point was picked without minimization.
    total = failures = 0
    for n in range(1, 5):
        edges = [(i, j) for i in range(n) for j in range(n) if i != j]
        for bits in product(range(2), repeat=len(edges)):
            reach = [{i} for i in range(n)]
            for (i, j), on in zip(edges, bits):
                if on:
                    reach[i].add(j)
            for k in range(n):
                for i in range(n):
                    if k in reach[i]:
                        reach[i].update(reach[k])
            smallest = min(map(len, reach))
            for i, row in enumerate(reach):
                returns = all(i in reach[u] for u in row)
                if len(row) == smallest:
                    assert returns
                failures += not returns
            total += 1
    assert failures
    print(total, "graphs,", failures, "failed unrestricted choices")


def converse():
    # Collision axes, with no constraint at (a,a). The auxiliary choice
    # is b at the baseline operator. At the chosen p it sees that same row.
    for corner in ALL:
        m = {(A, A): corner, (B, B): B, (B, A): A, (A, B): A}
        selector = {A: A, B: B, RAY: B}
        rows = {x: (m[selector[x], A], m[selector[x], B]) for x in selector}
        assert rows[RAY] == rows[B] and rows[A][1] == A
        assert (rows[RAY][0], rows[A][1], rows[A][rows[RAY][1]]) == (A, A, A)
    print("Both endpoint assignments and all four unused corners checked")


if __name__ == "__main__":
    test()
    periodic()
    selection()
    converse()
