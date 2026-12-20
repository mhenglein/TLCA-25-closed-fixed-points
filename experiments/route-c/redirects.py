"""Finite controls for the track quotient. Standard library, deterministic."""
from itertools import product
from colours import sections, words, run


def stable_pairs(rows, tables, memory):
    """Failure means an infinite path avoiding pointwise coincidence.

    Use the full shift here. Delete bad vertices that have no bad successor.
    Also test q q, represented by a fresh predecessor for each q.
    """
    size = len(rows)
    extended = rows + tuple((q, q) for q in range(size))
    pasts = words(memory)
    bad = set()
    for past in pasts:
        block = {0} | {h[past] for h in tables}
        for i, j in product(range(2*size), repeat=2):
            if i != j and not {i, j} <= block:
                bad.add((past, i, j))
    while True:
        nxt = {(u, i, j) for u, i, j in bad
               if any(((u+(b,))[1:], extended[i][b], extended[j][b]) in bad
                      for b in (0, 1))}
        if bad == nxt:
            break
        bad = nxt
    return {(i, j) for i, j in product(range(2*size), repeat=2)
            if not any((u, i, j) in bad for u in pasts)}


def compare():
    base = ((0, 0), (1, 1))
    count = extras = 0
    for spec in product(range(4), repeat=4):
        rows = base + (spec[:2], spec[2:])
        tables = tuple(sections(rows, 2))
        pairs = stable_pairs(rows, tables, 2)
        assert (0, 1) not in pairs
        for i in range(4):
            assert ((i, i+4) in pairs) == any((i, j) in pairs for j in (0, 1))
            extras += i >= 2 and (i, i+4) in pairs
        for i, j, k in product(range(8), repeat=3):
            assert ((i, j) in pairs) == ((j, i) in pairs)
            if (i, j) in pairs and (j, k) in pairs:
                assert (i, k) in pairs
        # Independent test by all words, given the small size of these graphs.
        for i, j in product(range(4), repeat=2):
            def at(q, w):
                dest = run(lambda s, b: rows[s][b], q, w)
                return 0 if any(h[w[-2:]] == dest for h in tables) else dest
            assert ((i, j) in pairs) == all(at(i, w) == at(j, w) for w in words(6))
        count += 1
    assert extras
    # Without sections the last-letter register is an extra idempotent.
    rows = base + ((2, 3), (2, 3))
    old = stable_pairs(rows, (), 1)
    assert (2, 6) in old and (2, 0) not in old and (2, 1) not in old
    assert (2, 0) in stable_pairs(rows, tuple(sections(rows, 1)), 1)
    print(count, "graphs,", extras, "nonterminal names of idempotents,",
          "uncollapsed register control passed")


def aliases():
    # Values 0,1 are distinct sinks. 2,3,4 alias any node or go silent.
    tests = 0
    for aliases in product(range(6), repeat=3):
        edges = tuple(enumerate(aliases, 2))
        paths = []
        for u in range(5):
            path = set()
            while u not in path and u != 5:
                path.add(u)
                if u < 2:
                    break
                u = aliases[u-2]
            paths.append(path)
        groups = [{i} for i in range(5)]
        for i, j in edges:
            if j != 5:
                both = groups[i] | groups[j]
                for k in both:
                    groups[k] = both
        for i, j in product(range(5), repeat=2):
            assert bool(paths[i] & paths[j]) == (j in groups[i])
        assert groups[0] != groups[1]
        tests += 1
    # A single silent state with self-loops would supply a constant section.
    # With a private chain two distinct locations never meet under equal shifts.
    def location(q, word, loop):
        for bit in word:
            if q == "parent":
                q = ("silent", 0)
            elif q[0] == "silent":
                q = ("silent", 0 if loop else q[1]+1)
        return q

    def matches(w, loop):
        return location("parent", w, loop) == location(("silent", 0), w, loop)
    for d in range(1, 9):
        assert all(matches(w, True) for w in words(d))
        assert not any(matches(w, False) for w in words(d))
    print(tests, "alias diagrams and silent-chain control passed")


def first_exit(w):
    # Literal expansion of y = y (y x), with x an advancing cycle.
    q = "y"
    for j, bit in enumerate(w, 1):
        q = {"y": ("y", "yx"), "yx": ("y", "x")}[q][bit]
        if q == "x":
            return j
    return None


def delays():
    checks = 0
    for length in range(1, 10):
        for background in words(length):
            prefix = tuple(b for a in background for b in (a, 0))
            assert first_exit(prefix) is None
            w = prefix + (1, 1)
            r = first_exit(w)
            assert r == len(w)
            for leaf in range(len(prefix)+1):
                for n in (r+1, 2*r+1):
                    for depth in (r, r+n, r+2*n):
                        assert (depth-leaf) % n != (depth-r) % n
                        checks += 1
    # A short fixed cycle may hide the lag.
    assert first_exit((1, 1)) % 2 == 0
    print(checks, "delayed exit comparisons and a short-cycle control passed")


if __name__ == "__main__":
    compare()
    aliases()
    delays()
