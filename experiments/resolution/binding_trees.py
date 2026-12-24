"""Finite tests for notes/resolution/binding-trees.md.

Compare the exact first lookup and all possible later marks against
the two-target implication, including examples needing arbitrarily
many indirect edges. Nothing finite tests the infinitary conclusion.
"""
from collections import Counter, deque
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from binding_order import checked, cells, stages  # noqa: E402
from persistent_cuts import app, lam  # noqa: E402


def alternating(k):
    # g D1 -> D1 G1 -> G1 D2 -> ... -> Gk D(k+1).
    # In the last call the push at (lambda b.b) d is from Gk.
    # After the lookup of b the next push comes from D(k+1).
    g = lam("d", app(lam("b", "b"), "d"))
    d = app(lam("j", "j"), app("f", "f"))
    for _ in range(k):
        g = lam("d", app("d", g))
        d = lam("e", app("e", d))
    return app(lam("g", app("g", d)), g)


def trials(term, n, k=None):
    events, _, gs, _, at, births = checked(term, n)
    # Construct edges independently from the intervals, then compare
    # their first recipients with those on the actual pending stack.
    starts = {}
    nexts = {p: set() for p in gs}
    for i, ev in enumerate(events):
        if ev.kind != "use":
            continue
        direct = {p for p, seq in gs.items() if p < i < seq[1]}
        assert direct == set(at[i]) & gs.keys()
        starts[i] = direct
        nexts[ev.source].update(direct)

    paths = {}

    def distances(x):
        if x not in paths:
            reached = {p: 1 for p in starts[x]}
            todo = deque(reached)
            while todo:
                a = todo.popleft()
                for b in nexts[a]:
                    if b not in reached:
                        reached[b] = reached[a]+1
                        todo.append(b)
            paths[x] = reached
        return paths[x]

    found = Counter()
    control = []
    for t in gs:
        later = births[t]
        assert len(later) == len(dict(later))
        for f, u in later:
            assert f < u < t and events[u].source == f
            for g, x in births[f]:
                assert g < x < f and events[x].source == g
                if (g, x) in later:
                    found[0] += 1
                    continue
                ds = distances(x)
                costs = [ds[d] for d, w in later if u < w and d < f and d in ds]
                assert costs, (t, f, u, g, x, later)
                found[min(costs)] += 1
                if k is not None and events[x].label == "g" and events[u].label == "b":
                    control.append((min(costs), len(costs)))
    if k is not None:
        assert control == [(2*k+1, 1)], (k, control)
    return found


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    controls = sum((trials(alternating(k), 0, k) for k in range(50)), Counter())
    examples = sum((trials(t, n) for t in (cells(), cells(True), stages())
                    for n in (1, 2, 4, 6, 8)), Counter())
    for name, result in (("alternating", controls), ("programs", examples)):
        print(name, "same lookup", result[0], "changed", result.total()-result[0],
              "max shortest path", max(result))


if __name__ == "__main__":
    main()
