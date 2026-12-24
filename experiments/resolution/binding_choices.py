"""Finite controls for notes/resolution/binding-choices.md.

The ground truth for ordinary push marks is literal substitution in
binding_order.replay. Test two distinct calculations of histories, one
backwards along pending slots and one forwards at references, against
those marks. Also test the crossings on a family with k rotating inputs.
This is not a decision procedure for the infinite walk.
"""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from binding_order import checked, cells, stages  # noqa: E402
from binding_trees import alternating  # noqa: E402
from persistent_cuts import app, lam  # noqa: E402


def rotation(k):
    names = [f"e{i}" for i in range(1, k)]
    c = lam(" ".join(["d", *names]),
            app("f", app(*names, app("d", "d"))))
    return app(c, c, *([app(c, c)] * (k - 1)))


def histories(term, steps, counts):
    events, stops, groups, _, at, births = checked(term, steps)
    # Links, including a target *on* a reference before its use.
    uses = []
    forward = [frozenset()]
    edges = {p: set() for p in groups}
    for t, e in enumerate(events):
        hs = forward[t]
        if e.kind == "use":
            a = e.source
            pop = groups[a][1]
            assert all(not events[x].source < pop < x for x in hs)
            hs = forward[a] | {t} | {x for x in hs if events[x].source > pop}
            # Compute actual direct reads by intervals, without using at.
            edges[a].update(p for p, seq in groups.items() if p < t < seq[1])
            uses.append(t)
        forward.append(hs)
    # A lookup is chosen precisely when none of the owners it reads
    # beneath has a chosen use. Solve in reverse order for each target.
    for t, e in enumerate(events):
        chosen = {}
        for x in reversed(uses):
            if x >= t:
                continue
            pending = set(at[x]).intersection(chosen)
            assert len(pending) <= 1
            if not pending:
                owner = events[x].source
                assert owner not in chosen
                chosen[owner] = x
        assert set(chosen.values()) == forward[t]
        if t in births:
            assert set(births[t]) == set(chosen.items())
            counts["push marks"] += 1
        if e.kind == "show":
            assert set(stops[e.time]) == set(chosen.items())
        counts["replay events"] += 1
        counts["direct visits"] += int(e.kind != "show")
    # Propagate the specified first lookup all the way through each
    # possible read path. Reachability uses the actual stack at x.
    paths = {p: set() for p in groups}
    for p in sorted(groups, key=lambda a: groups[a][1], reverse=True):
        for b in edges[p]:
            paths[p].update({b} | paths[b])
    for a in groups:
        for x in forward[a]:
            supplied = set()
            for b in at[x]:
                if b in paths:
                    supplied.update({b} | paths[b])
            for f in paths[a]:
                if x in forward[f]:
                    counts["retained"] += 1
                else:
                    assert f in supplied
                    counts["read paths"] += 1
                    if f not in at[x]:
                        counts["indirect"] += 1
    return events, groups, at, forward


def rotated(k, counts):
    n = 5 * k + 1
    ev, gs, at, marked = histories(rotation(k), n, counts)
    p = lambda y: ev[y].source
    pop = lambda y: gs[p(y)][1]
    d = {ev[a].time: a for a, seq in gs.items() if ev[seq[1]].label == "d"}
    assert len(d) == n + 1
    outside = [set() for _ in range(k)]
    read = [set() for _ in range(k)]
    for x, e in enumerate(ev):
        if e.kind == "use":
            (read if e.label == "d" else outside)[e.time % k].add(x)
    for i, t in d.items():
        # The d links refer to the previous activation of this
        # input, the e links to all its arrivals so far.
        c = i % k
        assert marked[t] == ({x for x in outside[c] if x < t} |
                             {x for x in read[c] if ev[x].time == i - k})
    # Restrict to whole intervals. At each display in this range
    # there is sufficient future to decide which outside uses span it.
    lo, hi = d[k], d[4 * k]
    colours = range(k)
    kept = []
    for c in colours:
        keep = set(range(lo, hi + 1))
        for y in outside[c]:
            keep.difference_update(range(p(y) + 1, y + 1))
        kept.append(keep)
        assert all(t in keep for i, t in d.items() if lo <= t <= hi and i % k == c)
        assert all(x in keep and x + 1 in keep for x in read[c] if lo <= x < hi)
    for a in colours:
        for b in colours:
            if a == b:
                continue
            assert not kept[a] & kept[b]
            for t in sorted(kept[a]):
                later = [s for s in kept[b] if t < s]
                if not later:
                    continue
                y = min(later) - 1
                assert y in outside[b] and p(y) < t <= y
                u, v = b, a
                while y < hi:
                    nexts = [z for z in outside[v] if p(z) in at[y]]
                    assert len(nexts) == 1
                    z, = nexts
                    assert z in outside[v] and p(z) < y < pop(z) < z
                    if u == b and y == min(later) - 1:
                        assert t <= p(z)
                    y, u, v = z, v, u
                    counts["alternating edges"] += 1
                    counts["direct edges"] += int(ev[t].kind != "show")
                counts["starts"] += 1
                counts["direct starts"] += int(ev[t].kind != "show")
    counts["ordered pairs"] += k * (k - 1)


def nested_reference():
    # The use of b stamps the reference to a and its child. Saving
    # before the b use is insufficient to exclude both selections.
    t = app(lam("a", app(lam("b", "b"), "a")), rotation(2))
    events, gs, at, marks = histories(t, 3, Counter())
    assert events[4].label == "b" and events[5].label == "a"
    assert gs[0][1] == 1 and events[5].source == 0 and not at[4]
    assert 6 in gs and marks[6] == {4, 5}


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    nested_reference()
    counts = Counter()
    for k in range(2, 9):
        rotated(k, counts)
    # One direct read. z selects the push in (lambda b.b) I with
    # the outer argument already pending. b is read in the same wait.
    ident = lam("w", "w")
    histories(app(lam("z", "z"), app(lam("b", "b"), ident), app("f", "f")), 0, counts)
    for k in range(18):
        histories(alternating(k), 0, counts)
    for t in (cells(), cells(True), stages()):
        for n in (1, 2, 4, 6):
            histories(t, n, counts)
    assert counts["read paths"] > counts["indirect"]
    for key in ("replay events", "direct visits", "push marks", "retained",
                "read paths", "indirect", "ordered pairs", "starts",
                "alternating edges", "direct starts", "direct edges"):
        assert counts[key]
        print(key, counts[key])


if __name__ == "__main__":
    main()
