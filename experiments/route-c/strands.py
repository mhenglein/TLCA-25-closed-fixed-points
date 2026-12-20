"""Finite checks for the core of a closed power law. No lambda definability test."""
from itertools import permutations, product


def expand(words, f, i):
    return {w[:i] + f[w[i]] + w[i+1:] for w in words}


def maps(k):
    # Do not assume that the two ways to expand each letter coincide.
    for f in permutations(product(range(k), repeat=2), k):
        left = {(*f[i], j) for i, j in f}
        if left == {(i, *f[j]) for i, j in f}:
            yield f


def shape(f):
    # Determine the predicted middle index from the FIRST letter only.
    mid = {a: f[a][1] for a, _ in f}
    for a, b in f:
        m = mid[a]
        assert f[b][0] == m
        assert f[m] == (m, m)
    words = set(f)
    for n in range(3, 9):
        predicted = {(a,) + (mid[a],)*(n-2) + (b,) for a, b in f}
        for i in range(n-1):
            assert expand(words, f, i) == predicted
        words = predicted
    return any((*f[a], b) != (a, *f[b]) for a, b in f)


def binary_rows():
    # Finite algebras only. Check the depth-three factorization with
    # independently chosen active inputs and both possible pins.
    count = 0
    for f in maps(2):
        for table in product(range(2), repeat=4):
            d = lambda x, y: table[2*x+y]
            if any(d(d(t,t), d(t,t)) != d(t,t) for t in range(2)):
                continue
            def row(i, x, t):
                return d(t, x) if i else d(x, t)
            def two(xs, t):
                leaves = dict(zip(f, xs))
                return d(*(d(*(leaves.get((a,b), t) for b in range(2)))
                           for a in range(2)))
            if any(d(*xs) != two(xs, t) for xs in product(range(2), repeat=2)
                   for t in range(2)):
                continue
            for t in range(2):
                s = d(t,t)
                for xs in product(range(2), repeat=2):
                    leaves = dict(zip(f, xs))
                    first = [s, s]
                    for a, _ in f:
                        m = f[a][1]
                        val = d(*(leaves.get((a,b), t) for b in range(2)))
                        first[f[a][0]] = row(m, val, s)
                        for u in range(2):
                            assert row(m, row(m, u, s), s) == row(m, u, s)
                    assert d(*first) == d(*xs)
                    count += 1
    return count


def exclusive():
    # Pin is None. Compose through a free name, never through two waits.
    def pairs(f):
        return ({(i, f[i]) for i in range(3)}
                | {(None, j) for j in range(3) if j not in f}
                | {(None, None)})

    choices = [f for f in product([None, 0, 1, 2], repeat=3)
               if len(set(f)-{None}) == sum(x is not None for x in f)]
    for f, g in product(choices, repeat=2):
        h = tuple(g[j] if j is not None else None for j in f)
        combined = {(i, k) for i, j in pairs(f) for b, k in pairs(g)
                    if j is not None and j == b}
        combined |= {(i, None) for i, j in pairs(f) if j is None}
        combined |= {(None, k) for b, k in pairs(g) if b is None}
        assert combined == pairs(h)
    # A matched variable also linked to the pin invalidates specialization.
    assert (0, None) not in pairs((0, 1, 2))
    print(len(choices)**2, "exclusive compositions on three variables")


def main():
    exclusive()
    accepted = asymmetric = 0
    for k in range(2, 6):
        good = mismatch = 0
        for f in maps(k):
            mismatch += shape(f)
            good += 1
        print(k, "letters:", good, "accepted,", mismatch, "not pointwise")
        accepted += good
        asymmetric += mismatch
    assert accepted == 2922 and asymmetric > 0
    print(binary_rows(), "binary row evaluations")
    # A single bijection without the two expansion paths is insufficient.
    bad = ((0, 1), (1, 0))
    assert expand(set(bad), bad, 0) != expand(set(bad), bad, 1)
    # This first bad map still passes one local middle equality.
    assert all(bad[a][1] == bad[b][0] for a,b in bad)
    other = ((0, 1), (0, 0))
    assert any(other[a][1] != other[b][0] for a,b in other)
    print("Larger alphabets UNKNOWN by enumeration")


if __name__ == "__main__":
    main()
