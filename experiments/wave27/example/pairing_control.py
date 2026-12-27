"""Finite-state control for the paired fixed-point construction.

For endomaps f and g define h(x,y) = (f(x), g(y)).  The lambda term in
pairing.lean is the beta analogue using Church pairs and projections.  This
bounded check verifies the exact product law for every map of size at most 3.
It is a control for the construction, not a model of the lambda-beta quotient.
"""

from itertools import product


def maps(size):
    return product(range(size), repeat=size)


def fixed(f):
    return {i for i, value in enumerate(f) if value == i}


def paired(f, g):
    return {(i, j): (f[i], g[j]) for i in range(len(f)) for j in range(len(g))}


def check(max_size=3):
    rows = 0
    examples = []
    for n in range(1, max_size + 1):
        for m in range(1, max_size + 1):
            for f in maps(n):
                for g in maps(m):
                    h = paired(f, g)
                    got = {pair for pair, image in h.items() if pair == image}
                    expected = {(i, j) for i in fixed(f) for j in fixed(g)}
                    assert got == expected, (f, g, got, expected)
                    rows += 1
                    if len(fixed(f)) == 2 and len(fixed(g)) == 2 and not examples:
                        examples.append((f, g, sorted(got)))
    print("PASS product fixed-point law for", rows, "finite map pairs")
    f, g, points = examples[0]
    print("example f =", f, "Fix(f) =", sorted(fixed(f)))
    print("example g =", g, "Fix(g) =", sorted(fixed(g)))
    print("Fix(pair) =", points)


if __name__ == "__main__":
    check()
