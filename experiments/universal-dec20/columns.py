"""Finite controls for §§201–204. A capped failure is UNKNOWN.

The tag shifts use literal beta reductions with the data positions free.
The finite tables do not test the actual kernels or lambda definability.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

from argument_row import header
from cuts import app, lam
from positive_row import shared
from schedule import ZERO, select, store, syntax

tests = Counter()


def shifts():
    # Keep two free positions for the alternative outputs. At each step
    # read a tag bit, ignoring the old zero. The same tag can be used
    # with a completely different field at the next step.
    for d in range(1, 5):
        for bits in product(range(2), repeat=d):
            new = [ZERO]+[select(0, bits, j) for j in range(d-1)]
            switch = app(select(0, bits, d-1), 2, 1)
            h = (header(store(bits, new), switch),)
            for raw in product(range(2), repeat=d):
                v = raw
                t = header(syntax(bits, v), 2)
                for _ in range(d+1):
                    p = syntax(bits, v)
                    v, pos = (0,)+v[:-1], v[-1]
                    want = lam(3, header(syntax(bits, v), pos))
                    # h has free fields indexed 1 and 0 outside its binder.
                    # At a matching step we also check propagation from
                    # the original source through all the previous steps.
                    t = (h, t)
                    assert shared(lam(3, t)) == want
                    for slot in (2, 1-pos):
                        assert shared(lam(3, (h, header(p, slot)))) == want
                    tests["steps"] += 1
                    tests["changed"] += 2


def fits(rows, n):
    return len({y for x, y in rows}) <= 1 or any(
        all(x[i] == y for x, y in rows) for i in range(n))


def partial_boolean():
    for n in range(1, 4):
        xs = tuple(product(range(2), repeat=n))
        programs = [tuple(x[i] for x in xs) for i in range(n)]
        programs += [(bit,)*len(xs) for bit in (0, 1)]
        for t in product((-1, 0, 1), repeat=len(xs)):
            if max(t) < 0:
                continue
            rows = [(x, y) for x, y in zip(xs, t, strict=True) if y >= 0]
            accepted = any(all(y < 0 or y == z for y, z in zip(t, p, strict=True))
                           for p in programs)
            assert accepted == fits(rows, n)
            tests["partial"] += 1
            if accepted:
                continue
            witness = {next(row for row in rows if row[0][i] != row[1])
                       for i in range(n)}
            if len({y for x, y in witness}) == 1:
                b = next(iter(witness))[1]
                witness.add(next(row for row in rows if row[1] != b))
            assert len(witness) <= n+1 and not fits(witness, n)
            tests["fail"] += 1
    for n in range(1, 9):
        sharp = [(tuple(int(i != j) for j in range(n)), 1) for i in range(n)]
        sharp.append(((int(n == 1),)*n, 0))
        assert not fits(sharp, n)
        assert all(fits(s, n) for s in combinations(sharp, n))
        tests["sharp"] += 1


def graph(k):
    # Bits for undirected nonloops. conn adds all edges witnessed by paths.
    edges = list(combinations(range(k), 2))
    universe = 1 << len(edges)
    conn = []
    for r in range(universe):
        links = [{i} for i in range(k)]
        for j, (a, b) in enumerate(edges):
            if (r >> j) & 1:
                group = links[a] | links[b]
                for i in group:
                    links[i] = group
        conn.append(sum(1 << j for j, (x, y) in enumerate(edges) if y in links[x]))

    def image(p):
        dest = []
        for a, b in edges:
            x, y = sorted((p[a], p[b]))
            dest.append(0 if x == y or x < 0 else 1 << edges.index((x, y)))
        ans = [0]
        for j, d in enumerate(dest):
            ans.extend([r | d for r in ans])
        return ans

    def strict(a, b):
        # The independent test checks *every* generating relation.
        return all(r & ~conn[a[r] | b[r]] for r in range(1, universe))

    pool = {}
    for p in product(range(-1 if k < 4 else 0, k), repeat=k):
        a = image(p)
        if strict(a, a):
            pool[p] = a
    tests["single"] += len(pool)
    longest = 0
    for a, b in combinations_with_replacement(pool.values(), 2):
        ok = strict(a, b)
        r = universe-1
        seq = []
        while r:
            seq.append(r)
            new = conn[a[r] | b[r]]
            assert not new & ~r
            if new == r:
                break
            r = new
        assert ok == (r == 0)
        if ok:
            assert len(seq) <= k-1
            longest = max(longest, len(seq))
            tests["joint"] += 1
        else:
            tests["separate"] += 1
    assert longest == k-1
    if k == 3:
        p, q = (0, 0, 1), (0, 2, 0)
        assert all(p[p[i]] == q[q[i]] == 0 for i in range(3))
        assert not strict(pool[p], pool[q])
        assert q[p[2]] == 2 and q[p[0]] == 0


if __name__ == "__main__":
    partial_boolean()
    for size in (2, 3, 4):
        graph(size)
    shifts()
    print(dict(sorted(tests.items())))
