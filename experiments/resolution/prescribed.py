"""Prescribed reductions, notes/resolution/prescribed.md.

Python 3.12 without -O. Check residuals by moving marked positions,
endpoints by parallel substitution and visit origins by machine runs.
"""
from collections import Counter
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from walk_words import (Limit, binder, contract, kind, positions, random_term,
                        redexes, run, subst)


def develop(t, marks, carry=(), *, last=False):
    """Contract exactly marks in one of two orders. Track carry separately."""
    marks, carry = set(marks), set(carry)
    steps = []
    while marks:
        if len(steps) >= 70:
            raise Limit
        nodes = dict(positions(t))
        if len(nodes) > 400:
            raise Limit
        old = set(redexes(t))
        assert (marks | carry) <= old
        r = (max if last else min)(marks)
        sites = [x[len(r) + 2:] for x, u in nodes.items()
                 if x.startswith(r + "00") and isinstance(u, int)
                 and binder(nodes, x) == r + "0"]

        def move(xs):
            out = set()
            for x in xs:
                if not x.startswith(r):
                    out.add(x)
                elif x.startswith(r + "00"):
                    out.add(r + x[len(r) + 2:])
                elif x.startswith(r + "1"):
                    out.update(r + s + x[len(r) + 1:] for s in sites)
                else:
                    assert x == r
            return out

        marks, carry = move(marks), move(carry)
        steps.append((t, r))
        t = contract(t, r)
    if sum(1 for _ in positions(t)) > 400:
        raise Limit
    assert carry <= set(redexes(t))
    return t, steps, carry


def full(t):
    """A full parallel round by structural recursion on the old term."""
    if kind(t) == "x":
        return t
    if kind(t) == "l":
        return (full(t[0]),)
    if kind(t[0]) == "l":
        return subst(full(t[0][0]), full(t[1]))
    return full(t[0]), full(t[1])


def lift_visits(steps, end):
    origin = list(range(len(end)))
    for t, r in reversed(steps):
        old = run(t, target=end, deleted=r)
        kept = [j for j, v in enumerate(old) if v.address != r
                and (v.owner < 0 or old[v.owner].address != r)]
        assert len(kept) == len(end)
        origin = [kept[i] for i in origin]
        end = old
    return end, origin


def follow(t, path, last):
    steps = []
    for marks in path:
        t, done, _ = develop(t, marks, last=last)
        steps.extend(done)
    return t, steps


def rectangle(t, left, top, counts):
    """Push left across top, row by row. Top starts with full rounds."""
    assert len(top) >= len(left)
    for i, marks in enumerate(left):
        across, x, a = [], t, marks
        for j, b in enumerate(top):
            u, _, ba = develop(x, a, b)
            v, _, ab = develop(x, b, a, last=True)
            assert develop(u, ba, last=True)[0] == develop(v, ab)[0]
            if j >= i:
                assert not ab
            across.append(ba)
            x, a = v, ab
            counts["squares"] += 1
        assert not a
        t = develop(t, marks)[0]
        top = across
    return left + top


def sample(t, rng):
    counts = Counter()
    x, left = t, []
    for _ in range(rng.randrange(1, 5)):
        rs = redexes(x)
        if not rs:
            break
        a = {r for r in rs if rng.randrange(2)} or {rng.choice(rs)}
        left.append(a)
        x = develop(x, a)[0]
    assert left
    n = len(left) + rng.randrange(2)
    top, u = [], t
    for _ in range(n):
        top.append(set(redexes(u)))
        v = develop(u, top[-1])[0]
        assert v == full(u)
        u = v
    path = rectangle(t, left, top, counts)
    walk = run(u, rng=rng)
    histories = []
    for edges in (top, path):
        for last in (False, True):
            end, steps = follow(t, edges, last)
            assert end == u
            histories.append(lift_visits(steps, walk))
    assert histories.count(histories[0]) == 4
    lifted, ids = histories[0]
    counts["rectangles"] += 1
    counts["extra round"] += n > len(left)
    counts["different orders"] += follow(t, top, False)[1] != follow(t, top, True)[1]
    counts["multiple stops"] += sum(e.action == "s" for e in walk) > 1
    counts["retained visits"] += len(ids)
    counts["deleted visits"] += len(lifted) - len(ids)
    return counts


def controls():
    ident = (0,)
    tail = ("f", "v")
    t = (ident, (ident, tail))
    end = (ident, tail)
    assert contract(t, "") == end == contract(t, "1")
    a, ia = lift_visits([(t, "")], run(end))
    b, ib = lift_visits([(t, "1")], run(end))
    assert a == b and ia == [3, 4, 5, 6] and ib == [0, 1, 2, 6]
    # The outer step copies or erases an inner mark.
    inner = (ident, tail)
    for body, wanted in [((0, 0), {"0", "1"}), ("v", set())]:
        _, _, copies = develop(((body,), inner), {""}, {"1"})
        assert copies == wanted
    # A new redex at the very same address is not a residual.
    delta = ((0, 0),)
    omega = (delta, delta)
    t, steps, carry = develop(omega, {""}, {""})
    assert t == omega and not carry and len(steps) == 1


def main():
    if not __debug__:
        raise SystemExit("assertions required")
    controls()
    rng = random.Random(261225)
    counts = Counter()
    for _ in range(5000):
        t = random_term(rng, 6)
        if not redexes(t):
            counts["no step"] += 1
            continue
        try:
            counts.update(sample(t, rng))
        except Limit:
            counts["unknown"] += 1
    print("prescribed", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
