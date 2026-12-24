"""Controls for the rank bound on consecutive transfers.

Run this file with Python 3.12 and assertions on. These examples display f
with just one argument. The empty-stack walk stops at that application.
"""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from binding_order import checked, stages  # noqa: E402
from persistent_cuts import app, lam  # noqa: E402


def extended(k):
    """Insert k separate eta wrappers at every positive countdown step."""
    zero = lam("v w", "v")
    succ = lam("c v w", app("w", "c"))
    initial = lam("k", app("f", "k"))
    n1 = app(succ, "n")
    finish = app("a", app("r", "r", n1, n1, "a"))
    names = ["a"] + [f"b{i}" for i in range(1, k + 1)]
    step = app("r", "r", "n", "l", lam("y", app(names[-1], "y")))
    for i in range(k, 0, -1):
        step = app(lam(names[i], step), lam("y", app(names[i - 1], "y")))
    r = lam("r n m a", app("m", finish, lam("l", step)))
    return app(r, r, zero, zero, initial)


def read_rank(events, groups, at):
    """Only edges from actual reads count. Use two ways to compute them."""
    owners = {p: set() for p in groups}
    rank = dict.fromkeys(groups, 0)
    for i, e in enumerate(events):
        if e.kind == "use":
            a = e.source
            assert groups[a][1] < i
            for b in at[i]:
                if b in groups:
                    owners[b].add(a)
                    rank[b] = max(rank[b], rank[a] + 1)
    for p, (_, close, *_) in groups.items():
        seen = {e.source for e in events[p+1:close] if e.kind == "use"}
        assert seen == owners[p]
        assert rank[p] == max((rank[a] + 1 for a in seen), default=0)
    return rank


def is_below(pred, u, v):
    while u < v:
        v = pred[v]
    return v == u


def path_test(events, groups, rank, spine):
    # Remove f heads. The preceding application is a stop and its
    # only child on the chosen walk is the operand. Keeping f as an
    # extra unary node below that stop gives the same ancestry test.
    base = [-1] + [e.source if e.kind == "use" else i
                   for i, e in enumerate(events[:-1])]
    for p, g in groups.items():
        assert all(is_below(base, g[1], i) for i in g[2:])
        assert base[p+1] == p
    for p, q in zip(spine, spine[1:]):
        assert is_below(base, groups[p][1], q)
    old = base
    counts, tree_depths = [], []
    for threshold in range(max(rank.values()) + 2):
        pred = base.copy()
        for i, e in enumerate(events[:-1]):
            if e.kind == "use" and rank[e.source] < threshold:
                pred[i+1] = i
        depth = [0]
        words = [""]
        for j in range(1, len(pred)):
            parent = pred[j]
            assert is_below(pred, old[j], parent)
            depth.append(depth[parent]+1)
            words.append(words[parent] + ("L" if parent == j-1 else "R"))
        # Direct word comparison also works for very deep finite trees.
        if threshold:
            assert all(prev_words[pred[j]] < prev_words[j]
                       for j in range(1, len(pred)))
            if tree_depths[-1] < 30:
                assert max(depth) + 2 <= 2**(tree_depths[-1]+1)
        streak = best = 0
        for p in spine:
            if rank[p] <= threshold:
                assert is_below(pred, p, groups[p][1])
                streak += 1
            else:
                streak = 0
            best = max(best, streak)
        assert best <= max(depth)
        counts.append(best)
        tree_depths.append(max(depth))
        old, prev_words = pred, words
    return counts, tree_depths


def project(data, target, doomed):
    events, marks, groups = data[:3]
    ev2, m2 = target[:2]
    erased = {e for p in doomed for e in groups[p]}
    kept = [v for v in range(len(events)) if v not in erased]
    ren = {v: i for i, v in enumerate(kept)}
    for v, e in zip(kept, ev2, strict=True):
        t = events[v]
        assert (t.kind, t.time, t.height, ren.get(t.source, -1)) == (
            e.kind, e.time, e.height, e.source)
    for m, n in zip(marks, m2, strict=True):
        assert tuple((ren[p], ren[u]) for p, u in m if p in ren) == n
    return kept


def compare(k, n):
    data = checked(extended(k), n)
    target = checked(extended(k - 1), n)
    events, marks, groups, _, at, _ = data
    rank = read_rank(events, groups, at)
    label = {p: events[g[1]].label for p, g in groups.items()}
    spine = sorted(p for p, name in label.items()
                   if name == "a" or name.startswith("b"))
    rows = (n+1)*n//2
    assert len(spine) == n+1 + rows*(k+1)
    for t, mark in enumerate(marks):
        assert [p for p, _ in mark if p in spine] == [
            p for p in reversed(spine) if events[p].time <= t]
    blocks = [[p for p in spine if label[p] == f"b{i}"]
              for i in range(1, k+1)]
    assert all(len(group) == rows for group in blocks)
    assert all(rank[p] == 0 for group in blocks for p in group)

    def cut(group):
        doomed = set(group)
        for p in group:
            assert len(groups[p]) - 2 == n+1-events[p].time
            for x in groups[p][2:]:
                assert len(at[x]) == 1
                y, = at[x]
                assert label[y] == "y" and groups[y][1] == x+1
                doomed.add(y)
        return project(data, target, doomed)

    shift = dict(zip(cut(blocks[0]), cut(blocks[-1]), strict=True))
    for block in zip(*blocks, strict=True):
        assert [shift[p] for p in block[1:]] == list(block[:-1])
    assert all(shift[p] == p for p, name in label.items() if name in {"r", "a"})
    counts, depths = path_test(events, groups, rank, spine)
    assert counts[0] == k
    assert max(rank[p] for p in spine) >= rows
    shows = sum(events[i].kind == "show" for i in shift)
    assert shows == n + 1
    return rows, len(shift) - shows, shows, counts, depths


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    assert stages() == extended(0)
    totals = [0, 0, 0]
    for k in (1, 2, 3, 5, 8):
        for n in (1, 2, 4, 6):
            rows, matches, shows, counts, depths = compare(k, n)
            totals[0] += rows
            totals[1] += matches
            totals[2] += shows
        print("wrappers", k, "stage", n, "longest rank-zero block", counts[0],
              "instrumented depths", depths[0], "to", depths[-1])
    print("20 comparisons, rows", totals[0], "visits", totals[1],
          "extra shows", totals[2])
