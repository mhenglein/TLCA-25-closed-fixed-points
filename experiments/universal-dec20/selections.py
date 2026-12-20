"""Checks for §§38–40. Python 3.12, one worker.

Finite maps in blocks() check equations, not lambda realizability.
The de Bruijn test uses sample payloads. The depth test follows one branch
in a shared finite expansion, with arbitrary initial and outside symbols.
"""
from itertools import product

from cuts import redexes
from replay import at, nodes
from zero_power import I, K, O, app, beta, fill, lam, stats


def blocks():
    bits = range(2)
    pairs = list(product(bits, repeat=2))
    for table in product(pairs, repeat=4):
        f = dict(zip(pairs, table))
        solutions = {s for s in pairs if f[s] == s}
        left = [t for t in pairs if all(
            f[t[y], y][0] == t[y] for y in bits)]
        right = [t for t in pairs if all(
            f[x, t[x]][1] == t[x] for x in bits)]
        covers = []
        for j, rows in enumerate((left, right)):
            sets = {}
            for t in rows:
                kept = {s for s in solutions if t[s[1-j]] == s[j]}
                def insert(x):
                    return (x, t[x]) if j else (t[x], x)
                reduced = {x for x in bits if f[insert(x)][1-j] == x}
                assert kept == set(map(insert, reduced))
                assert len(kept) == len(reduced)
                sets[t] = kept
                stats["reductions"] += 1
            covers.append(sets)
        universal = bool(left and right)
        for p, q in product(left, right):
            common = covers[0][p] & covers[1][q]
            assert common == {(x, y) for x, y in pairs
                              if p[y] == x and q[x] == y}
            stats["both"] += 1
            stats["no_simultaneous"] += not common
            universal &= bool(common)
        if not universal or len(solutions) < 2:
            continue
        # On finite tables take subfamilies of admitted selections too.
        # This permits unselectable replies even on a two-element input.
        def subsets(rows):
            for mask in product([0, 1], repeat=len(rows)):
                if any(mask):
                    yield [v for v, keep in zip(rows, mask) if keep]
        for a, b in product(subsets(left), subsets(right)):
            fam = [sets[t] for sets, ts in zip(covers, (a, b)) for t in ts]
            if any(len(x) > 1 for x in fam):
                stats["kept_two"] += 1
                continue
            assert all(x == fam[0] and len(x) == 1 for x in fam)
            for u in solutions-fam[0]:
                for j, rows in enumerate((a, b)):
                    for t in rows:
                        assert t[u[1-j]] != u[j]
                        stats["frozen_alternative"] += 1
            stats["same_singleton"] += 1
    for key in ("no_simultaneous", "kept_two", "same_singleton"):
        assert stats[key]


def protect(z, q):
    if isinstance(z, int):
        return z
    if len(z) == 1:
        return lam(1, protect(z[0], q+1))
    return app(q, protect(z[0], q), protect(z[1], q))


def restore(t, p, target):
    if isinstance(target, int):
        assert at(t, p) == target
        return t
    if len(target) == 2:
        assert at(t, p+(0, 0)) == I
        t = beta(t, p+(0,))
    for side, v in enumerate(target):
        t = restore(t, p+(side,), v)
    return t


def guarded():
    forward, stop, p = lam(2, app(1, 0)), lam(2, I), -10
    for m in range(2, 5):
        pi = [lam(m, m-1-i) for i in range(m)]
        for payload in (I, app(I, O)):
            z = [app(O, lam(1, app(0, e, payload))) for e in pi]
            head = app(1, *(protect(v, 2) for v in z))
            args = lam(1, app(0, *(app(4, 4, 3, e, 1) for e in pi)))
            d = lam(4, app(head, args))
            dp = lam(4, app(p, head, args))
            assert not list(redexes(d)) and not list(redexes(dp))
            for value, body in [(forward, d), (stop, lam(4, I))]:
                tc = beta(fill(dp, p, value), (0,)*5)
                assert beta(tc, (0,)*4) == body
            for i, e in enumerate(pi):
                for t in (I, app(I, K), O):
                    all_calls = lam(1, app(0, *(app(d, d, I, f, t) for f in pi)))
                    u = app(d, d, I, e, t)
                    if t != O:
                        assert not any(at(u, a) == O for a in nodes(u))
                    for depth in reversed(range(4)):
                        u = beta(u, (0,)*depth)
                    assert u[1] == all_calls
                    for depth in range(m, 0, -1):
                        u = beta(u, (0,)*depth)
                    assert restore(u, (0,), z[i]) == app(z[i], all_calls)
                    stats["unfolded"] += 1
            # Drop the guards. Ω now occurs inside the terminal itself.
            assert any(at(lam(4, app(app(1, *z), args)), a) == O
                       for a in nodes(lam(4, app(app(1, *z), args))))


def offsets():
    # One changed occurrence in the last step of each group of r.
    cut, outside, seed = object(), object(), object()
    for m in range(2, 6):
        for mask in product((0, 1), repeat=m):
            active = [i for i in range(m) if mask[i]]
            for j, k in product(active, range(m)):
                if j == k or (not all(mask) and mask[k]):
                    continue
                for r in range(1, 8):
                    row = tuple(seed if b else outside for b in mask)
                    for group in range(6):
                        for stage in range(r):
                            row = tuple((i, row) if b else outside
                                        for i, b in enumerate(mask))
                        updated = list(row)
                        if all(mask):
                            updated[k] = cut
                        else:
                            children = list(row[j][1])
                            assert children[k] is outside
                            children[k] = cut
                            updated[j] = (j, tuple(children))
                        row = tuple(updated)
                    cur = row[j]
                    observed = []
                    for depth in range(6*r):
                        i, children = cur
                        assert i == j
                        if children[k] is cut:
                            observed.append(depth)
                        cur = children[j]
                    assert cur is seed
                    expected = list(range(r-1, 5*r, r) if all(mask)
                                    else range(0, 6*r, r))
                    assert observed == expected
                    stats["proper" if not all(mask) else "full"] += 1
                    if r > 1:
                        assert len(observed) < 5*r
                        stats["sparse"] += 1


if __name__ == "__main__":
    blocks()
    guarded()
    offsets()
    for key in sorted(stats):
        print(key, stats[key])
