"""Finite metric controls for route-c-schedules.md. No equality oracle."""
from itertools import product


def distance(p, q):
    assert len(p) == len(q)
    return max(abs(x-y) for x, y in zip(p, q))


def extends(samples):
    # On an integer sup grid the lower envelope of the cones is a
    # nonexpansive extension. Clamp the result into the output interval.
    def f(p):
        return min(4, min(v + distance(p, q) for q, v in samples))

    if not all(f(p) == v for p, v in samples):
        return False
    for p in product(range(5), repeat=2):
        for q in product(range(5), repeat=2):
            assert abs(f(p)-f(q)) <= distance(p, q)
    return True


def local_tables():
    # Can four separately nonexpansive tables pass without the lift?
    # Paths 0 -> x -> 4 and 0 -> y -> 4. Both waits return 2.
    ab = (0, 4)
    mid = (2, 2)
    cases = []
    for x, q, y, z in product(range(5), repeat=4):
        if not (x <= 2 and max(abs(x-q), q) <= 1):
            continue
        if (extends([(ab, 0), (mid, x)]) and
                extends([(ab, x), (mid, 4)]) and
                extends([(ab, 0), (mid, y)]) and
                extends([(ab, y), ((q, q), 4), ((0, x), z)])):
            cases.append((x, q, y, z))
            assert z >= 3
            # The two required readings of the common lift cannot coexist.
            assert z > distance((0, 4, 2, 2), (2, 2, 0, 4))
    assert cases
    print("separate tables admit (x,q,y,z):", cases)


def scales():
    for n in range(1, 65):
        # First midpoint cost r. The worst second radius is ceil(r/2).
        r = (n+1)//2
        for x in range(r+1):
            radius = min(max(abs(x-q), q) for q in range(n+1))
            assert radius <= (r+1)//2
        assert (r + (r+1)//2 < n) == (n == 4 or n >= 6)
    # The proof chooses the second midpoint after x. No one q works
    # for all opposite directions on this path at radius one.
    def dist(u, v):
        return abs(u-v)
    assert all(any(max(dist(x, q), dist(0, q)) <= 1 for q in range(-2, 3))
               for x in (-2, 2))
    assert not any(all(max(dist(x, q), dist(0, q)) <= 1 for x in (-2, 2))
                   for q in range(-2, 3))
    print("64 radii and dependent midpoint control passed")


if __name__ == "__main__":
    local_tables()
    scales()
