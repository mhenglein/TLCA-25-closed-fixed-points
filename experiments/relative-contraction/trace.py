"""Finite set controls for the selector and proof arguments."""
import json
from itertools import permutations, product


def need(ok):
    if not ok:
        raise AssertionError("finite control failed")


def factors(n, k):
    # Each factor has an extra two-cycle and a tail to a fixed point.
    fs = [list(range(n)) + [n+1, n, j % n] for j in range(k)]
    fixed = {x for x in product(range(n+3), repeat=k)
             if all(f[v] == v for f, v in zip(fs, x))}
    # Independently close anchors under splicing one coordinate.
    anchors = {(i,) * k for i in range(n)}
    seen = set(anchors)
    todo = list(anchors)
    while todo:
        x = todo.pop()
        for y in anchors:
            for j in range(k):
                z = x[:j] + (y[j],) + x[j+1:]
                if z not in seen:
                    todo.append(z)
                    seen.add(z)
    need(fixed == seen and len(seen) == n ** k)
    for x in seen:
        r = tuple((a+1) % n for a in x)
        need(r != x and r in fixed)
    if k > 1:
        need(anchors < seen)
    return len(seen)


def dependencies():
    trials = rounds = 0
    for rank in permutations(range(7)):
        for bound in range(9):
            # Code i is the earliest permitted exit. Failure needs an
            # instruction of strictly lower rank that survives the cutoff.
            live = set(range(min(7, bound)))
            trials += 1
            while live:
                smaller = {i for i in live if any(rank[j] < rank[i] for j in live)}
                need(smaller < live)
                live = smaller
                rounds += 1
    # A self-dependency would defeat this pruning.
    rank = [0, 1]
    live = {0}
    need({i for i in live if any(rank[j] <= rank[i] for j in live)} == live)
    return dict(trials=trials, rounds=rounds, self_loop_survives=True)


if __name__ == "__main__":
    rows = {str(n): [factors(n, k) for k in range(1, 5)] for n in (2, 3, 4)}
    print(json.dumps(dict(fixed=rows, dependencies=dependencies()),
                     indent=2, sort_keys=True))
