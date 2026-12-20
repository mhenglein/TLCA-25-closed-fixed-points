"""Test the directed distance obstruction. Only finite graphs and tables."""

from itertools import product


def close(n, edges):
    out = [{i} for i in range(n)]
    for x, y in edges:
        out[x].add(y)
    return out


def ball(out, x, n):
    seen = {x}
    for _ in range(n):
        seen = set().union(*(out[t] for t in seen))
    return seen


def diamond(out):
    return all(out[x] & out[y] for row in out for x, y in product(row, repeat=2))


def test_cones():
    # Compare ordinary undirected distance against common successor radius.
    count = 0
    for n in range(1, 5):
        pairs = [(i, j) for i, j in product(range(n), repeat=2) if i != j]
        for bits in product((0, 1), repeat=len(pairs)):
            edges = {(i, j) for (i, j), b in zip(pairs, bits) if b}
            out = close(n, edges)
            if not diamond(out):
                continue
            count += 1
            und = close(n, edges | {(j, i) for i, j in edges})
            for x, y in product(range(n), repeat=2):
                for k in range(n):
                    if y in ball(und, x, k):
                        assert ball(out, x, k) & ball(out, y, k)
                        break
                # A two-edge path with no one-step common target is directed.
                if y in ball(und, x, 2) and not out[x] & out[y]:
                    assert y in ball(out, x, 2) or x in ball(out, y, 2)
    print("reflexive diamond graphs through order four:", count)


def control():
    # c=0, d=2. Generate the full relation by actual unary tables on c,d.
    A = range(5)
    edges = {(x, y) for x, y in product(A, repeat=2) if -1 <= y - x <= 2}
    out = close(len(A), edges)
    c, d = 0, 2

    def D(x, y):
        return 0 if x == y else 2 if (x, y) == (0, 4) else 1

    def witness(i, j):
        # Up by at most two, down by at most one. Compress the reverse walk.
        return (i, i + 1 if j == i + 2 else j, j, j, j)

    unary = {witness(i, j) for i, j in edges}
    assert {(f[c], f[d]) for f in unary} == edges
    assert all((f[x], f[y]) in edges for f in unary for x, y in edges)
    assert all((D(x, z), D(y, w)) in edges
               for (x, y), (z, w) in product(edges, repeat=2))
    assert all(D(x, x) == c for x in A) and D(0, 4) == d
    assert diamond(out)
    assert all(ball(out, x, 4) == set(A) for x in A)
    assert c not in out[d] and c in ball(out, d, 2)
    assert 4 not in out[0] and 4 in ball(out, 0, 2)
    assert not out[0] & out[4]
    # No pair of controls meeting at c can give these two outputs at d.
    assert all(not {0, 4} <= row for row in out)
    print("five-point control:", len(edges), "edges, return 2, input 2")


if __name__ == "__main__":
    test_cones()
    control()
