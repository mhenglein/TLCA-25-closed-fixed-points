"""Finite checks of the rooted history construction, not a beta separation test."""
from itertools import combinations, product
from math import inf
from splitting import nodes, words, paths


def intervals():
    # Word w denotes the dyadic interval with boundary numbers lo,hi.
    # Final leaves stand for paths. Skip each absent leaf by merging boundaries.
    count = 0
    for depth in (1, 2, 3):
        n = 2**depth
        gaps = []
        for w in nodes(depth):
            length = 2**(depth-len(w))
            start = int('0'+w, 2) * length
            gaps.append((start, start+length))
        for live in range(1, 1 << n):
            def profile(x):
                return live & ((1 << x)-1)
            assert profile(0) == 0 and profile(n) == live
            for lo, hi in gaps:
                mask = (1 << hi) - (1 << lo)
                assert profile(lo) ^ profile(hi) == live & mask
                # Test every possible selected collection of descendants by
                # its leaf union, including late deaths. Premises are edges.
                for picked in range(1 << (hi-lo)):
                    need = live & mask
                    marked = picked << lo
                    actual = all(profile(i) == profile(i+1) or (marked >> i) & 1
                                 for i in range(lo, hi))
                    assert actual == (need & ~marked == 0)
                    count += 1
    print(count, "finite interval covers")


def graph(n, edges):
    ds = [[0 if u == v else inf for v in range(n)] for u in range(n)]
    for u,v in edges:
        ds[u][v] = ds[v][u] = 1
    for w,u,v in product(range(n), repeat=3):
        ds[u][v] = min(ds[u][v], ds[u][w]+ds[w][v])
    return ds


def ranks():
    # Compare the graph criterion with exhaustive labellings into a path.
    # Both zero terminals must be far from both high terminals.
    checked = 0
    for n in (4, 5):
        pairs = list(combinations(range(n), 2))
        for picks in product((0,1), repeat=len(pairs)):
            edges = [p for p, yes in zip(pairs, picks) if yes]
            ds = graph(n, edges)
            for bound in (1, 2, 3, 4):
                def valid(row):
                    return all(abs(row[x]-row[y]) <= 1 for x,y in edges)
                row = [min(bound, ds[0][i], ds[1][i]) for i in range(n)]
                ok = all(row[i] == bound for i in (2,3))
                assert valid(row)
                assert ok == any(valid((0,0,bound,bound,*extra))
                                 for extra in product(range(bound+1), repeat=n-4))
                checked += 1
    # Just testing distance from a changing pair ignores a possible shortcut
    # through the two permanent terminals.
    bad = graph(4, [(0,2)])
    assert bad[1][3] == inf and bad[0][2] == 1
    print(checked, "two-source rank tests, including disconnected graphs")


def shifts():
    # Edge i is used at different times on its two ends. Advance copies
    # together so each common internal vertex has the same final time.
    checked = 0
    for steps in range(1, 5):
        for times in product(range(3), repeat=2*steps):
            shifts = [0]
            for k in range(1, steps):
                shifts.append(shifts[-1] - times[2*k-1] + times[2*k])
            offset = -min(shifts)
            ends = [shifts[i//2]+offset-t for i,t in enumerate(times)]
            assert ends[1:-1:2] == ends[2:-1:2]
            assert min(shifts)+offset >= 0
            checked += 1
    # Same-level transport is essential for a single tolerance step:
    # a shifted identity edge need not stay an identity on an integer orbit.
    assert 3-1 != 3-2
    print(checked, "time alignments for equational chains")


def merges():
    # Clopen names are tables at depth two. Group by the currently possible
    # leaves. The retained representative must stay in the same later group.
    names = list(range(16))
    rows = []
    for n in range(2, 7):
        leaves = {int(v[:2],2) for v in words(n) if v in paths(n)}
        active = sum(1 << j for j in leaves)
        assert active
        order = [0,15]+names[1:-1]
        row = [next(y for y in order if (x^y)&active == 0) for x in names]
        assert row[0] == 0 and row[15] == 15
        for old in rows:
            assert all(row[old[x]] == row[x] for x in names)
        rows.append(row)
    assert len(set(rows[0])) > len(set(rows[-1]))
    print("late merges", [len(set(row)) for row in rows])


def differences():
    # Check both directions even for incomparable sets. Distances count atoms.
    checked = 0
    for n in range(1, 5):
        full = (1 << n) - 1
        edges = [(x,y) for x,y in combinations(range(full+1),2)
                 if (x^y).bit_count() == 1]
        ds = graph(full+1, edges)
        for x,y in product(range(full+1), repeat=2):
            gap = min(ds[p][q] for p in (full,x) for q in (0,y))
            assert ds[x][y] == (x^y).bit_count()
            assert gap >= (x & ~y).bit_count()
            checked += 1
    print(checked, "ordered clopen pairs with independent atom changes")


if __name__ == "__main__":
    intervals()
    ranks()
    shifts()
    merges()
    differences()
