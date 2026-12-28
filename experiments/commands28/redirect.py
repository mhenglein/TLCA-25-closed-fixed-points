"""Audit simultaneous redirections on the second graph from comparisons.md."""
from collections import Counter
from hashlib import sha256
import itertools
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from systems import classes


def support(n):
    k, z, p, a, d, _ = range(n, n+6)
    return [('J', p), ('T', k, z), ('P', z, k), ('e0',), ('e1',), ('D', k, a, d)]


def same(graph, x, y):
    """Direct unfolding comparison without computing equivalence classes."""
    pairs = [(x, y)]
    seen = set()
    while pairs:
        i, j = pairs.pop()
        if (i, j) in seen or i == j:
            continue
        seen.add((i, j))
        u, v = graph[i], graph[j]
        if u[0] != v[0]:
            return False
        pairs.extend(zip(u[1:], v[1:], strict=True))
    return True


def check(rows):
    # D has matching argument labels, N mismatching labels. Input is an
    # already flattened second graph with the first components fixed.
    n = len(rows)
    g = dict(enumerate(list(rows) + support(n)))
    before = None
    gone = set()
    rounds = 0
    while True:
        ids = classes(g, dict.fromkeys(g, 0))
        if before is not None:
            images = {}
            for i, u in before.items():
                assert images.setdefault(u, ids[i]) == ids[i]
        take = [i for i, row in g.items()
                if row[0] == 'D' and ids[row[2]] == ids[row[3]]]
        assert all(i < n and i not in gone for i in take)
        if not take:
            break
        before = ids
        gone.update(take)
        for i in take:
            g[i] = g[n]
        rounds += 1
        assert rounds <= n

    # Compare against every original equation, using the final children
    # from that equation, even when an output has since been replaced.
    for i, row in enumerate(list(rows) + support(n)):
        if row[0] in ('D', 'N'):
            eligible = row[0] == 'D' and same(g, row[2], row[3])
            assert eligible == (i in gone) == same(g, i, n)
            assert g[i] == (g[n] if eligible else row)
        else:
            assert g[i] == row
    return rounds, sorted(gone)


def batches():
    for n in (1, 2):
        # Exhaustive: all references to the n unknowns, marker and e0.
        args = list(range(n+1)) + [n+3]
        rows = [('J', i) for i in args]
        rows += [(op, i, j) for op in ('P', 'T') for i in args for j in args]
        rows += [(op, p, i, j) for op in ('D', 'N')
                 for p in args for i in args for j in args]
        yield f"all-{n}", itertools.product(rows, repeat=n)
    rng = random.Random(2805)
    for n in (5, 15, 32):
        def draw():
            op = rng.choice(['J', 'P', 'T', 'D', 'D', 'D', 'D', 'N'])
            arity = {'J': 1, 'P': 2, 'T': 2, 'D': 3, 'N': 3}[op]
            return (op, *(rng.randrange(n+6) for _ in range(arity)))
        yield f"seed-{n}", (tuple(draw() for i in range(n)) for _ in range(2000))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    stats = {}
    for family, pool in batches():
        digest, counts = sha256(), Counter()
        for rows in pool:
            rounds, gone = check(rows)
            counts[rounds] += 1
            digest.update(repr((rows, rounds, gone)).encode() + b"\n")
        stats[family] = dict(cases=sum(counts.values()), rounds=dict(counts),
                             sha256=digest.hexdigest())

    for n in (1, 2, 4, 8, 16, 32, 64):
        rows = [('D', n, n, n)] + [('D', n, n, i) for i in range(n-1)]
        assert check(rows) == (n, list(range(n)))
    # An isolated change can break an old equality. A parallel one cannot.
    g = dict(enumerate([('D', 2, 2, 2), ('D', 2, 2, 2)] + support(2)))
    assert same(g, 0, 1)
    g[0] = g[2]
    assert not same(g, 0, 1)
    g[1] = g[2]
    assert same(g, 0, 1)
    print(json.dumps(dict(program_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          controls=stats, longest_cascade=64, isolated_change="broken",
                          seed=2805), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
