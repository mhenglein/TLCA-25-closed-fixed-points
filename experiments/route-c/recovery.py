"""Checks of the identities and bounds in route-c-recovery.md. No β oracle."""

from itertools import product


def half(n):
    return (n + 1) // 2


def interpolate(A, C, D, b, tag):
    """Free expressions reduced only by the two stated readings of M."""
    p = A(b)
    assert p == C(b)

    def M(x, y, u, v):
        if (u, v) == (p, p):
            if (x, y) == (p, p):
                assert A(D(x, y)) == C(D(u, v))
            return A(D(x, y))
        if (x, y) == (p, p):
            return C(D(u, v))
        return tag, x, y, u, v

    def L(x, y):
        return M(A(x), C(x), A(y), C(y))

    def T(x):
        return D(A(x), C(x))

    for x in ("a", "b", "fresh"):
        assert L(x, b) == A(T(x))
        assert L(b, x) == C(T(x))
        assert D(L(x, x), L(x, x)) == b
        assert D(L(x, b), L(b, x)) == T(T(x))


def readings():
    a, b = "a", "b"

    def P(s, y):
        return "p" if (s, y) == (a, b) else ("P", s, y)

    def Q(s, y):
        return "p" if (s, y) == (a, b) else ("Q", s, y)

    def D(x, y):
        if x == y:
            return b
        return a if (x, y) == (P(b, a), Q(b, a)) else ("D", x, y)

    def B(s, y):
        return D(P(s, y), Q(s, y))

    def h(s):
        y = a
        for _ in range(6):
            y = B(s, y)
        return y

    assert h(b) == a
    interpolate(lambda x: P(a, x), lambda x: Q(a, x), D, b, "M1")
    interpolate(lambda x: P(h(x), x), lambda x: Q(h(x), x), D, b, "M2")
    print("both readings on each set of controls passed")


def distances():
    for length in range(57, 4097):
        power = (length + 7) // 8
        assert 7 * power < length <= 8 * power
    # Exhaust every admissible upper distance, without assuming tight bounds.
    feasible = []
    for x, y, z, first, second, last in product(range(5), repeat=6):
        if x > half(8) or y > half(x) or z > half(y):
            continue
        if first > z or second > first or last > half(8):
            continue
        feasible.append(first + second + last)
    assert max(feasible) == 6
    print("largest possible length from the three bounds:", max(feasible))


def control():
    # On a path, joint nonexpansiveness and the first bound alone are possible.
    path = range(-8, 9)
    a, b = 8, 0

    def P(s, y):
        return y

    def Q(s, y):
        return max(-8, s - 8)

    def D(x, y):
        return half(max(0, x - y))

    def B(s, y):
        return D(P(s, y), Q(s, y))

    edges = [(x, y) for x, y in product(path, repeat=2) if abs(x-y) <= 1]
    for f in (P, Q, D, B):
        assert all(abs(f(x, u) - f(y, v)) <= 1
                   for (x, y), (u, v) in product(edges, repeat=2))
    assert all(D(t, t) == b for t in path)
    assert P(a, b) == Q(a, b) and B(b, a) == a
    assert all(abs(B(a, B(a, x))) <= half(abs(x)) for x in path)

    def T(x):
        y = a
        for _ in range(6):
            y = B(x, y)
        return B(y, x)

    assert T(b) == b and T(T(a)) == 8 > half(a)
    print("path control passes H but fails T at distance", T(T(a)))


if __name__ == "__main__":
    readings()
    distances()
    control()
