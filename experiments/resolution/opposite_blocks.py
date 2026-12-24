"""Opposite movements in an actual finite comparison and in ordered lists.

Use Python 3.12 without -O. Term syntax and the two selection algorithms
are as in backwards_paths. The finite examples do not give an infinite walk.
"""

import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from backwards_paths import Trace, lift, pairs
from walk_words import binder, kind, path, positions, run


def chain(n, delay):
    # b0 = lambda v. f v, b(i+1) = lambda v. bi v, finally bn w.
    t = (0, "w")
    for _ in range(delay):
        t = ((0,), t)
    for i in reversed(range(n + 1)):
        t = ((t,), ((1, 0),) if i else (("f", 0),))
    return t


def strong(nodes, root, v):
    assert v.startswith(root)
    if "1" in v[len(root):]:
        return True
    h, cleared = 1, False
    for i in range(len(root), len(v)):
        h = max(0, h + (1 if kind(nodes[v[:i]]) == "a" else -1))
        cleared |= not h
    return cleared and h > 0


def tests(s, r):
    # Separate the older-reference condition from the operand condition.
    nodes = dict(positions(s))
    uses = [v for v in nodes if isinstance(nodes[v], int)
            and binder(nodes, v) == r + "0"]
    older = [v for v in nodes if v.startswith(r + "1")
             and isinstance(nodes[v], int) and len(binder(nodes, v)) < len(r)]
    return (any(strong(nodes, r + "1", v) for v in older),
            any("1" in v[len(r)+2:] for v in uses), len(uses))


def components(arcs):
    result = []
    for a, b in sorted((min(x, y), max(x, y)) for x, y in arcs):
        assert a < b
        if result and result[-1][1] >= a:
            result[-1][1] = max(result[-1][1], b)
        else:
            result.append([a, b])
    return result


def compare(n, k, delay, counts):
    original = chain(n, delay)
    prefix = ["00" * (n + 1)] * delay
    suffix = [r for i in range(k) for r in ["00" * (n - i)] * 2]
    p = path(original, prefix + suffix)
    q = path(original, prefix + ["", "10"] * k)
    assert p[-1][2] == q[-1][2] == chain(n - k, 0)
    for s, r, _ in p:
        a, b, _ = tests(s, r)
        assert not (a and b)
    final = run(p[-1][2])
    old, ps = lift(p, final, Counter())
    check, qs = lift(q, final, Counter())
    assert old.walk == check.walk == run(original)
    h = dict(zip(ps, qs, strict=True))
    ev = old.walk
    arcs = [(x, y) for x, y in h.items() if ev[x].action != "s"]
    positive, negative = components(arcs)
    assert all(positive[0] <= x < y <= positive[1] or
               negative[0] <= y < x <= negative[1] for x, y in arcs)
    c, j, t = positive[1], negative[0], negative[1]
    assert ev[c].action == ev[t].action == "l" and t in h
    assert j - c == 1 + 3 * delay
    # Compute the list from the actual marked pop, not the known chain.
    cut = sorted((ev[x].owner, x) for x, _ in pairs(old.forest[t])
                 if ev[x].owner < c < x)
    assert len(cut) == n + 1
    assert all(old.stack[x] for _, x in cut)
    assert len({old.stack[x][0] for _, x in cut}) == len(cut)
    g = {i: cut.index((h[b], h[x])) for i, (b, x) in enumerate(cut) if b in h}
    assert g == {i: i + k for i in range(n + 1 - k)}
    r = max(g)
    delta = g[r] - r
    assert 0 < delta <= len(p)
    # The gap is inside the lifetime of an actual matched binding.
    a, y = cut[g[r]]
    assert a < c + 1 <= j < y
    depth = max(len(v) for s, _, _ in p for v, _ in positions(s))
    assert j - c <= y - a <= (depth + 1) * 4 ** (len(p) - 1)
    # Check every lost group after r, in the order of actual removal.
    active = {b: (b, x) for b, x in cut}
    when = {}
    for step, (s, u, out) in enumerate(p):
        now = Trace(s, run(s))
        kept = {}
        for i, e in enumerate(now.walk):
            if e.address != u and (e.owner < 0 or now.walk[e.owner].address != u):
                kept[i] = len(kept)
        for key, (b, x) in list(active.items()):
            if b in kept:
                active[key] = kept[b], kept[x]
                continue
            assert key not in when and (b, x) == active[max(active)]
            assert now.walk[b].address == u
            assert tests(s, u) == (True, False, 1)
            assert all(i == x for i, v in enumerate(now.walk)
                       if v.action == "x" and v.owner == b)
            when[key] = step
            del active[key]
        assert len(kept) == len(run(out))
    assert list(when) == [b for b, _ in cut[r+1:]][::-1]
    counts["pairs"] += 1
    counts["last uses"] += len(when)
    counts["extra visits"] = max(counts["extra visits"], j - c - 1)


def orders():
    # Allow repeated groups, holes at either end and both orientations.
    # An interior group after the first survivor must keep its first birth.
    counts = Counter()
    for n in range(2, 9):
        for cuts in product((False, True), repeat=n - 1):
            groups = [0]
            for new in cuts:
                groups.append(groups[-1] + int(new))
            first = [groups.index(j) for j in range(groups[-1] + 1)]
            for size in range(1, n):
                indices = list(combinations(range(n), size))
                for ps in indices:
                    lo, r = groups[ps[0]], groups[ps[-1]]
                    if any(first[i] not in ps for i in range(lo + 1, r + 1)):
                        continue
                    a = [groups[i] for i in ps]
                    for qs in indices:
                        b = [groups[i] for i in qs]
                        g = dict(zip(a, b, strict=True))
                        if (len(set(g.values())) != len(g) or
                                any(g[i] != j or i == j for i, j in zip(a, b, strict=True))):
                            continue
                        for i in g:
                            if i > g[i]:
                                continue
                            counts["forward"] += 1
                            assert all(s in g and g[s] >= s + g[i] - i
                                       for s in range(i, r + 1))
                            assert g[r] > r and first[g[r]] not in ps
                            counts["nonfirst image"] += qs[-1] != first[g[r]]
                            counts["multiple omissions"] += groups[-1] - r > 1
    return counts


def arbitrary_cut():
    # A finite empty-stack transfer crosses an arbitrary earlier pop.
    t = ((((0,), 0),), (0,))  # (lambda d. (lambda w. w) d) I
    trace = Trace(t, run(t))
    d = 0
    cut = trace.pops[2]
    selected = dict(pairs(trace.forest[-1]))
    x, = [u for u in selected if trace.walk[u].owner == d]
    assert d < cut < x and not trace.stack[x]
    print("arbitrary cut", cut, x)


def relative_height():
    # Same bottom is possible. Count only paths whose minimum is
    # strictly below both endpoints. A direct operator choice is legal
    # at zero and the unit-height calculation still counts a push.
    rows = Counter()
    for length in range(1, 9):
        for word in product("pcl", repeat=length):
            for start in range(1, 6):
                a, low, h, hit = start, start, 1, False
                for x in word:
                    if x == "c" and a:
                        break
                    a = max(0, a + int(x == "p") - int(x == "l"))
                    low = min(low, a)
                    h = max(0, h + (1 if x != "l" else -1))
                    hit |= not h
                else:
                    if low < min(a, start):
                        assert hit and h > 0
                        rows["drops"] += 1
                        rows["same bottom"] += low > 0
    return rows


if __name__ == "__main__":
    assert __debug__
    cases = Counter()
    for n in range(1, 10):
        for k in range(1, n + 1):
            for delay in (0, 1, 4):
                compare(n, k, delay, cases)
    print("finite", dict(cases))
    arbitrary_cut()
    print("height", dict(relative_height()))
    print("order", dict(orders()))
