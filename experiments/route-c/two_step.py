"""Falsification controls for two-step recovery. Finite tables are not λβ."""

from collections import Counter
from itertools import product


def check(A, D, P, Q, a, b):
    """Find either a concrete exchange or a nonconstant periodic answer."""
    u, p = P[b], P[a]
    assert p == Q[b] and all(D[i, i] == b for i in A)
    assert D[u, Q[a]] == a != b
    H = tuple(D[p, Q[t]] for t in A)
    assert H[b] == b
    # g_n(z) = D(P z, Q(g_{n-1}(z))), starting with constant a.
    g = (a,) * len(A)
    x, path = a, []
    while x not in path:
        assert g[b] == a and g[a] == x
        if x == b:
            # D(P(g z), Q z) now violates the switch law at a.
            assert P[g[b]] == Q[b] and D[P[g[a]], Q[a]] == a
            return "exchange", len(path)
        path.append(x)
        g = tuple(D[P[z], Q[g[z]]] for z in A)
        x = H[x]
    # Replay the period from the repeated input with no use of g.
    period = len(path) - path.index(x)
    y = x
    for _ in range(period):
        assert y != b
        y = D[p, Q[y]]
    assert y == x
    return "cycle", period


def exhaustive(n):
    A = range(n)
    a, b = 1, 0  # by relabelling
    unary = list(product(A, repeat=n))
    off = [(i, j) for i, j in product(A, repeat=2) if i != j]
    totals = Counter()
    for data in product(A, repeat=len(off)):
        D = dict(zip(off, data))
        D.update({(i, i): b for i in A})
        for P, Q in product(unary, repeat=2):
            if P[a] == Q[b] and D[P[b], Q[a]] == a:
                totals[check(A, D, P, Q, a, b)] += 1
    expected = n ** (2*n - 1) * (n-1) // n * n ** (len(off)-1)
    assert sum(totals.values()) == expected
    print(n, expected, sorted(totals.items()))


def five():
    A = range(5)
    D = {(i, j): 0 if i == j else 2 if (i, j) == (0, 4) else 1
         for i, j in product(A, repeat=2)}
    P, Q = (0, 1, 2, 2, 2), (2, 3, 4, 4, 4)
    assert check(A, D, P, Q, 2, 0) == ("cycle", 1)
    assert D[2, Q[2]] == D[2, Q[1]] == 1
    print("five-point graph fails at H(2)=H(1)=1")


if __name__ == "__main__":
    for size in (2, 3):
        exhaustive(size)
    five()
