"""Finite arithmetic diagnostics for notes/universal-dec20.md.

Use Python 3.10+ from the repository root. Letters are formal symbols.
These tests do not check beta reductions or the hypotheses of Cross readings.
"""
from collections import Counter
from itertools import product

A, B = "a", "b"
U, V, W = "u", "v", "w"


def G(x):
    return x if x in (A, B) else ("G", x)


def J(x):
    if x == V:
        return U
    if x == W:
        return W
    return "J", x


cells = ((W, W, A, W), (U, V, A, U), (U, V, B, V))
contexts = {
    "id": lambda x: x,
    "G": G,
    "J": J,
    "JG": lambda x: J(G(x)),
}


def parity_system():
    # Represent c(a)=0 and c(b)=1. All other entries are independent
    # except for the specified equations, e.g. J(W)=W and J(V)=U.
    rows = {}
    for name, h in contexts.items():
        for u, v, t, y in cells:
            row = {h(y)} ^ {h(G(u))} ^ {h(G(v))} ^ {h(G(t))}
            rows[name + "." + y] = row - {A}

    # A subsystem is inconsistent exactly when some XOR of its rows
    # is the equation 0=1. Exhaust the 4096 XORs including the empty one.
    conflicts = []
    for bits in product((0, 1), repeat=len(rows)):
        use = [name for name, bit in zip(rows, bits) if bit]
        out = set()
        for name in use:
            out ^= rows[name]
        if out == {B}:
            conflicts.append(use)
    assert conflicts == ["id.w id.u G.u G.v J.w J.v JG.u JG.v".split()]
    print("Inconsistent row combinations", len(conflicts))
    for conflict in conflicts[:3]:
        print("  ", " ".join(conflict))


def count(x, m, gamma, n):
    # Backwards expansion of the list reading on the formal expressions
    # e(x). Unwrap one step per current node. This does not use (6) or (8).
    state = Counter({x: 1})
    for _ in range(n):
        out = Counter()
        for node, w in state.items():
            if node == A:
                continue
            if node == B:
                out[B] += w
            elif node == U or node == V:
                out[U] += w
                out[V] += (m - 1)*w
                if node == V:
                    out[B] += w
            elif node == W:
                out[W] += m*w
            elif node[0] == "G":
                out[node[1]] += w
            else:
                assert node[0] == "J"
                out[node] += w
                out[node[1]] += (m - 1)*w
        state = out
    return state[B] + gamma*state[J(A)]


def residual(h, cell, m):
    u, v, t, y = cell
    return h(y) - h(G(u)) - (m - 1)*h(G(v)) - h(G(t)) + m*h(A)


def score_tests():
    total = 0
    for m, gamma, n in product(range(2, 8), (0, 1), range(1, 10)):
        total += 1
        def c(x):
            return count(x, m, gamma, n)
        assert c(A) == 0 and c(B) == 1
        assert c(V) == m**(n - 1) and c(U) == c(V) - 1
        assert all(residual(c, cell, m) == 0 for cell in cells)
        assert residual(lambda x: c(J(x)), cells[2], m) == 1 - m + m*gamma
        if n == 1:
            # At this depth the unprocessed second test can fail.
            assert residual(lambda x: c(G(x)), cells[2], m) == -1
        else:
            assert all(residual(lambda x: c(G(x)), cell, m) == 0 for cell in cells)
            assert (c(W) - c(V)) % m == 0
            assert (c(J(W)) - c(J(V))) % m == 1
        assert all(residual(lambda x: 0, cell, m) == 0 for cell in cells)
    print("Formal score cases", total)


if __name__ == "__main__":
    parity_system()
    score_tests()
