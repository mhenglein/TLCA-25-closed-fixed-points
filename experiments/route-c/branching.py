"""Check the numerical obstruction, independently of lambda realizability."""
from collections import deque
from itertools import product


def admissible(margins, gains):
    # Test the forward late-departure bound from the initial spelling.
    # At the i,j split, the earlier route has remaining slack p_i - g_i.
    return all(gains[i] > margins[i] or gains[j] <= 3
               for j in range(len(gains)) for i in range(j))


def shortest(margins, goal):
    # Independent breadth first search on all interleavings of unit gains.
    zero = (0,) * len(goal)
    queue = deque([(zero, 0)])
    visited = {zero}
    while queue:
        old, time = queue.popleft()
        if old == goal:
            return time
        for state in product(*[(i, i+1) if i < cap else (i,)
                               for i, cap in zip(old, goal)]):
            if state not in visited and admissible(margins, state):
                visited.add(state)
                queue.append((state, time+1))
    return None


def schedules():
    tests = 0
    for n in range(1, 4):
        for p in product((3, 4, 5, 6), repeat=n):
            for extra in (1, 3, 5):
                # Required final gains for the single-section estimate.
                target = tuple(x+extra for x in p)
                assert shortest(p, target) == sum(x-3 for x in p) + extra + 3
                tests += 1
    # Three units of margin do not suffice to serialize the fourth rise.
    assert all(admissible((3,)*80, (g,)*80) for g in range(7))
    # Checking only final errors would allow these gains in five rounds.
    assert admissible((4,)*3, (5,)*3)
    assert shortest((4,)*3, (5,)*3) == 7
    print(tests, "shortest schedules and both boundary tests passed")


def crossing(k, m, n):
    # The two columns are actual numbers at X and P, not just differences.
    # At every iteration swap the columns and add the length of the prefix.
    length = k+1+m
    h = m+length
    rows = [(length, 0)]
    for _ in range(n):
        a, b = rows[-1]
        rows.append((b+length, a+length))
    prices = list(zip(*rows))
    for i, (x, y) in enumerate(rows):
        split = k+i*length
        assert split - min(x, y) == k and abs(x-y) == length
        for side in prices:
            if side[i] <= split:
                assert all(d >= split+h-2 for d in side[i+1:])
    # In each arm let all high costs be reached in parallel. This passes
    # the endpoint-only check but fails during the path, on the fourth gain.
    for side in prices:
        p = tuple(k+i*length-d for i, d in enumerate(side) if d == i*length)
        assert admissible(p, (length,)*len(p))
        assert not admissible(p, (4,)*len(p))
        assert 3 + sum(x-3 for x in p[:-1]) + length-3 > length
    return len(rows)


if __name__ == "__main__":
    schedules()
    count = sum(crossing(k, m, 65) for k in (4, 21, 1000, 10**8)
                for m in (20, 40, 5000))
    print(count, "alternating departures pass the pair gaps but fail the parallel schedule")
