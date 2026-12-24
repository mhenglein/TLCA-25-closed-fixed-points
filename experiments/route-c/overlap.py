"""Finite controls for route-c-overlap.md. No infinite wait is simulated."""
from itertools import product
from math import comb

import beta
import reference
from feedback_rows import contract
from trace_width import I, OMEGA


def masks(tree, above=0):
    # A forest of possible nested sites. A node adds a nonempty bit set.
    for bits, children in tree:
        assert not bits & above
        yield above | bits
        yield from masks(children, above | bits)


def forest(n):
    return [(1 << j, forest(j)) for j in range(n)]


def check_counts():
    for n in range(1, 11):
        xs = list(masks(forest(n)))
        assert sorted(xs) == list(range(1, 1 << n))
        for k in range(1, n+1):
            assert sum(x.bit_count() == k for x in xs) == comb(n, k)

    # Exhaust all ordered forests up to 4 nodes, including coincident sites.
    counts = [0]*5
    for m in range(1, 5):
        for parents in product(*(range(i+1) for i in range(m))):
            for labels in product(range(1, 4), repeat=m):
                paths = [0]
                for p, label in zip(parents, labels):
                    if paths[p] & label:
                        break
                    paths.append(paths[p] | label)
                else:
                    if set(paths) == set(range(4)):
                        counts[m] += 1
                        assert any(p and p != 3 for p in paths)
                        assert m >= 3
    assert counts[3] > 0 and not any(counts[:3])
    print("full two-bit forests by size", counts, "subset trees through 10")


def click(t, path):
    a = contract(beta.steps, t, path)
    assert a == contract(reference.steps, t, path)
    return a


def enter(t, sites):
    # Head machine on the original occurrence tree, no path compression.
    stack, env, pos, seen = [], (), (), 0
    for _ in range(120):
        if not stack:
            seen |= sites.get(pos, 0)
        if t == OMEGA:
            return seen
        if isinstance(t, int):
            t, env, pos = env[t]
        elif beta.app(t):
            stack.append((t[1], env, pos + (1,)))
            t, pos = t[0], pos + (0,)
        elif stack:
            env = (stack.pop(),) + env
            t, pos = t[0], pos + (0,)
        else:
            return seen
    raise AssertionError("bounded control did not finish")


def check_beta():
    outer, inner = (1,), (1, 1)
    # Mark the supplied argument and the zero inside it independently.
    z = I, OMEGA
    for op, expected in [(I, 3), ((OMEGA,), 0), (beta.parse("λx.x x"), 0),
                         (beta.parse("λx.(λu.x) x"), 3)]:
        t = op, z
        assert enter(t, {outer: 1, inner: 2}) == expected
        r = click(t, ())
        if op == I:
            assert enter(r, {(): 1, outer: 2}) == 3
        elif op == (OMEGA,):
            assert r == OMEGA
        elif r == (z, z):
            assert enter(r, {(0,): 1, (1,): 1, (0, 1): 2, inner: 2}) == 0
        else:
            assert click(r, ()) == z
            assert enter(r, {(0, 0): 1, (0, 0, 1): 2, outer: 1, inner: 2}) == 3

    # Replacing a marked binder by a variable breaks replay at its application.
    t = I, OMEGA
    assert click(t, ()) == OMEGA
    assert not list(p for p, _ in beta.steps(((0, OMEGA),)) if p == (0,))
    # Two masks at a single site distinguish neither singleton.
    assert enter(t, {outer: 3}) == 3
    print("named and index contractions agree; entry, copying, erasure, binder control")


if __name__ == "__main__":
    check_counts()
    check_beta()
