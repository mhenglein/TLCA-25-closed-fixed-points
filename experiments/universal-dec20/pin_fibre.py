"""§§271–276. Finite controls for the two lists and the common order.

Tests of β paths use two substitution routines. Finite relations below
model the indicated comparisons only. Timeouts give no negative evidence.
"""
from collections import Counter
from itertools import product

from cuts import I, O, app, lam, redexes
from first_layer import block, numeral, pair, s, stats as inner
from replay import at, nodes
from two_hit import beta, tests as replayed

stats = Counter()
A = lam(2, app(1, 1, 0))
T = app(A, A, I)
R = T, I


def K(x):
    # All constants passed here are closed.
    return lam(1, x)


def pin_shapes():
    ops = [(A, A)]
    for _ in range(10):
        ops.append(lam(1, (ops[-1], 0)))
    for i, v in enumerate(ops[:-1]):
        t = v, I
        assert sum(at(t, p) == ops[0] for p in nodes(t)) == 1
        for p in redexes(t):
            r = beta(t, p)
            assert r in {(ops[k], I) for k in (i+1, max(i-1, 0))}
            stats["wrapper"] += 1
        while t != T:
            t = beta(t, ())
        assert (v, I) != O

    for j in range(3):
        a = pair(numeral(j), s)
        block(j, (T, a), O, (O, a))
        # The erased operand may use the enclosing name. Its
        # surviving replacement cannot be assumed to have operand I.
        src = lam(1, (K(O), (0, (T, a))))
        assert beta(src, (0,)) == lam(1, O)
        after = lam(1, (T, (0, (K(I), a))))
        assert beta(after, (0, 1, 1)) == lam(1, (T, (0, I)))
        stats["open_operand"] += 1
    stats["front_vs_back"] = inner["front_vs_back"]

    # Two distinct slot values U,Y are represented by zero constants
    # here, testing the substitutions only, not F-fixedness.
    u, y = (O, I), (O, O)
    for h, k, l in ((K(y), T, K(u)), (T, K(u), T)):
        def on_i(op):
            return R if op == T else beta((op, I), ())
        x, z, w = map(on_i, (h, k, l))
        if k == T:
            assert (x, w, z, z) == (y, u, R, R)
        else:
            assert (x, w, z, z) == (R, R, u, u)
        stats["repeat_switch"] += 1


def order_check(mode):
    # Compute the possible pairs bottom up for the finite Common
    # comparison from targeted Lean test 79. Position 0 is literal.
    b, front, extra = -1, -2, -3
    levels = 4
    c = list(range(levels))
    if mode == "repeat":
        c[1] = c[0]
    alphabet = set(c) | {b, front, extra}
    pairs = list(product(alphabet, repeat=2))
    literal = {(i, i) for i in alphabet}
    children = literal
    bad = set()
    for k in reversed(range(levels)):
        tail = {c[k], extra}
        if mode == "down":
            tail.update(c[:k])
        if mode == "up":
            tail.update(c[k+1:])
        if mode == "target":
            tail.add(b)
        possible = set()
        for p, q in product(range(4), repeat=2):
            for x, y in pairs:
                def match(j):
                    left = alphabet if j < p else {x} if j == p else tail
                    right = {front} if j < q else {y} if j == q else {c[k]}
                    return any((i, r) in (literal if j == 0 else children)
                               for i in left for r in right)
                if all(match(j) for j in range(1+max(p, q))):
                    possible.add((x, y))
                stats["slot_tests"] += 1
        children = possible
        for x, y in possible:
            if y in {b, *c[:k]} and x != y and x not in c[k:]:
                bad.add((k, x, y))
    if mode == "full":
        assert not bad
    else:
        assert bad, mode
    stats[f"bypass_{mode}"] = len(bad)


def paths(f, x):
    seen = []
    while x not in seen:
        seen.append(x)
        x = f[x]
    return seen, seen.index(x)


def short_prefixes():
    # Finite paths with two fresh inputs and the exceptional set
    # W union {D_1,D_2}. Check (753) up to each n_i against all
    # future positions using first repeats. This is not a λ-model.
    for n in (5, 6, 7):
        for row in product([0, *range(4, n)], repeat=n-1):
            f = (0,) + row
            w = {0, *paths(f, 3)[0]}
            orbits = [paths(f, x) for x in (1, 2)]
            for lim in product(range(3), repeat=2):
                ends = list((1, 2))
                for i, k in enumerate(lim):
                    for _ in range(k):
                        ends[i] = f[ends[i]]
                exc = w | set(ends)
                if any(f.count(f[j]) > 1 for j in range(n) if j not in exc):
                    stats["excluded_maps"] += 1
                    continue
                stats["tables"] += 1
                for i, k in enumerate(lim):
                    seq, start = orbits[i]
                    assert start > k
                    assert not (set(seq[:k+1]) & (w | set(orbits[1-i][0])))
                    stats["prefixes"] += k+1
    assert stats["tables"] and stats["excluded_maps"]


def schedule():
    # Finite programmed events. None in a reply slot prescribes
    # nonreturn for this test only. A finite trace is not a decision.
    answer, stop, unknown = "next", "base", "UNKNOWN"

    def gate(n, event, alarm):
        for stage in range(n, 9):
            if alarm is not None and alarm <= stage:
                return stop
            if event is not None and event <= stage:
                return answer
        return unknown

    for reply in product((None, 0, 3, 5), repeat=6):
        for alarm in range(6):
            row = [gate(k, r, alarm) for k, r in enumerate(reply)]
            assert row[alarm] == stop
            j = row.index(stop)
            assert all(item == answer for item in row[:j])
            assert j == next(k for k, t in enumerate(reply)
                             if k >= alarm or t is None or t >= alarm)
            stats["fallback"] += 1
        row = [gate(k, r, None) for k, r in enumerate(reply)]
        if unknown in row:
            assert row.index(unknown) == reply.index(None)
            stats["unknown"] += 1
        else:
            assert all(item == answer for item in row)
            stats["six_hits"] += 1


if __name__ == "__main__":
    pin_shapes()
    for test in ("full", "repeat", "up", "down", "target"):
        order_check(test)
    short_prefixes()
    schedule()
    stats["dual_steps"] = replayed["steps"]
    print(dict(sorted(stats.items())))
