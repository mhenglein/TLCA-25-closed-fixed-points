"""Finite checks for §§48–51. No enumeration of lambda fixed sets.

Negative indices in the syntax checks are rigid free variables. The second
field check works with formal words after deletion of the unit. The finite
graph checks do not implement a self-referential list in the lambda calculus.
"""
from itertools import permutations, product

from field_cycle import bind, pi
from zero_power import app, lam, normal, power, stats


def first_field(r):
    q = r + 2
    sigma = [0, 1, *range(3, q), 2]
    xs = list(reversed(range(q)))
    s = lam(q+1, app(q, *(xs[j] for j in sigma)))
    e = lam(q+1, app(q, *xs))
    raw = lam(q+2, app(q+1, app(q, *xs), *xs[1:]))
    d = bind(-10, bind(-11, app(s, app(raw, -10, -11))))
    labels = [pi(q, i) for i in range(q)]
    u, v = labels[:2]
    z = -7
    assert normal(power(s, r, z)) == normal(app(e, z))
    assert normal(app(e, app(s, z))) == normal(app(s, z))
    for x in [z, *labels]:
        moved = normal(app(s, x))
        assert normal(app(d, u, x)) == normal(app(d, x, u)) == moved
        assert normal(app(d, v, x)) == v
        stats['axis_inputs'] += 1
    c = labels[2]
    orbit = []
    for _ in range(r):
        orbit.append(c)
        c = normal(app(s, c))
    assert c == labels[2] and len(set(orbit)) == r
    for i, j in product(range(q), repeat=2):
        w = normal(app(d, labels[i], labels[j]))
        expected = sigma[j if i == 0 else i]
        assert w == labels[expected]
        if i >= 2 and j in {i, 1}:
            assert w == normal(app(s, labels[i]))
            stats["cycle_pairs"] += 1
        stats["label_pairs"] += 1
    # E is an actual expansion. Replacing it by the identity on raw syntax
    # would already give a different beta-normal form at this variable.
    assert normal(power(s, r, z)) != z
    # For a cycle of length >1, omitting the inverse in the lift misroutes it.
    if r > 1:
        assert normal(app(s, labels[2])) != labels[2]
        stats["inverse_needed"] += 1


def words(n):
    # q visible labels, n-q other values. Give the latter every possible
    # first projection among the labels. Both axes and all overlaps occur.
    universe = range(n)
    b, a = 0, 1

    def c(x, y):
        return tuple(v for v in (x, y) if v != b)

    def B(x):
        return c(b, x)

    for q in range(3, n+1):
        for p in product(range(q), repeat=n-q):
            proj = (*range(q), *p)

            def target(x, y):
                # S^(r-1) cancels the outer S on labels.
                return proj[x] or proj[y]

            labels = {B(i): i for i in universe}
            broken = False
            for x, y in product(universe, repeat=2):
                assert c(b, x) == B(x) == c(x, b)
                word = c(x, y)
                t = target(x, y)
                for test in (x == y, x == a, y == a, x < q and y < q):
                    if test:
                        assert labels.setdefault(word, t) == t
                        stats["graph_links"] += 1
                if word in labels and labels[word] != t:
                    broken = True
            assert all(labels[B(i)] == i for i in universe)
            # Trying to send EVERY pair to a periodic lift identifies the
            # axis values of x and Z(P x) for an off-image x.
            assert broken == (q < n)
            stats["overreach"] += broken
            stats["word_graphs"] += 1


def slots():
    # Three slots. An event can assign only slots still free. Try all
    # schedules of two proposals and a forced initial assignment.
    initial = (0, None, None)
    requests = list(product((None, 0, 1), repeat=3))
    for x, y in product(requests, repeat=2):
        for queue in permutations([x, y, initial]):
            val = [None]*3
            seen = []
            for req in queue:
                used = [i for i, v in enumerate(req) if v is not None]
                if any(val[i] is not None for i in used):
                    if any(val[i] not in (None, req[i]) for i in used):
                        stats["stale"] += 1
                    continue
                for i in used:
                    val[i] = req[i]
                seen.append(req)
            assert val[0] is not None
            for req in seen:
                assert all(v is None or val[i] == v for i, v in enumerate(req))
            stats["schedules"] += 1
    # Keep one value per slot. If two such assignments have opposite
    # labels, there cannot be one actual lift accepting both.
    # Give a binary observer three places with the first and last
    # referring to the same slot. Unknown denotes absence from the
    # promise. Verify the common-label criterion under all partial tables.
    tuples = list(product((0, 1), repeat=3))
    for table in product((None, 0, 1), repeat=8):
        rows = dict(zip(tuples, table))
        outcomes = [rows[x, y, x] for x, y in product((0, 1), repeat=2)]
        possible = [k for k in (0, 1) if all(v in (None, k) for v in outcomes)]
        assert bool(possible) == (0 not in outcomes or 1 not in outcomes)
        stats["partial_tables"] += 1
        stats["excluded_lifts"] += not possible
        # Splitting the repeated slot can falsely exclude a lift.
        stats["false_splits"] += bool(possible) and 0 in table and 1 in table
    assert stats["false_splits"] > 0
    # A four-entry claim with a hidden high column in the proof. Taking
    # just its first entry fails for some permitted supports.
    for proof in product(range(6), repeat=4):
        for limit in range(5):
            if any(j > limit for j in proof):
                assert max(proof) > limit
                stats["proofs"] += 1
                stats["first_too_small"] += proof[0] <= limit
    assert stats["stale"] and stats["first_too_small"]


if __name__ == "__main__":
    slots()
    for period in range(1, 8):
        first_field(period)
    for size in range(3, 9):
        words(size)
    print(dict(sorted(stats.items())))
