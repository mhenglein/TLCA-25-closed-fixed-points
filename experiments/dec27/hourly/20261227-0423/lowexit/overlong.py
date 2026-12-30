"""Symbolic check of the overlong-continuation obstruction.

This does not implement beta reduction.  It checks the height recurrence
already assumed in the v2 field argument, a(C[y]) = min(L, 1+a(y)).
"""


def height(l, y, L):
    return min(L, 1 + y)


def check(L, d):
    assert d + 1 < L
    original = d
    continued = height(L, original, L)
    assert continued == d + 1
    assert continued > original
    return original, continued


if __name__ == "__main__":
    rows = [check(L, d) for L in range(3, 32) for d in range(L - 1)]
    print("overlong rows", len(rows), "PASS")
