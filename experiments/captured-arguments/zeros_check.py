"""Exhaust the guarded swap skeleton. Realize each leaf choice separately."""
from collections import Counter
from itertools import product
import json

from background_check import ap, lam, swap, head, isapp, islam, steps, paths, walk
from sites_check import insert


def scoped(t, bound=0):
    # Only the inert new letters X, Y, z can be free.
    if isinstance(t, str):
        return t in ("X", "Y", "z")
    if isinstance(t, int):
        return t < bound
    return all(scoped(s, bound + islam(t)) for s in t)


def parts(t):
    if isinstance(t, tuple):
        for u in t:
            yield u
            yield from parts(u)


def path(t, x):
    if t == x:
        return ()
    if isinstance(t, tuple):
        for d, v in enumerate(t):
            a = path(v, x)
            if a is not None:
                return (d,) + a
    return None


def follow(t, word):
    for a in word:
        t = t[a]
    return t


def replace(t, word, x):
    if not word:
        return x
    a, *rest = word
    return tuple(replace(u, rest, x) if i == a else u for i, u in enumerate(t))


def expose(t):
    for i in range(16):
        if islam(t):
            return i
        t = head(t)
        assert t is not None
    raise AssertionError("no binder within the test bound")


def skeleton():
    first = swap("X", "Y")
    second = swap("Y", "X")
    states, edges = walk(first, lambda _: None, cap=80)
    assert second in states
    bins = Counter()
    locs = set()
    for t in states:
        assert head(t) in states
        assert all(u in states for u in steps(t))
        assert len(paths(t, "X")) == len(paths(t, "Y")) == 1
        for s in parts(t):
            if not isinstance(s, str) and scoped(s):
                bins[expose(s)] += 1
        locs.add((path(t, "X"), path(t, "Y")))
    t = first
    for i in range(11):
        assert t != second
        t = head(t)
    assert t == second
    return dict(reducts=len(states), edges=edges, proper_parts=sum(bins.values()),
                head_steps_to_binder=dict(sorted(bins.items())), swap_steps=11,
                distinct_ordered_pairs_of_positions=len(locs))


old = ap("d", "d")
D = lam("d", swap(old, old))
A = ap(D, D)
F = lam("z", swap("z", A))
left = path(swap("X", "Y"), "X")
right = path(swap("X", "Y"), "Y")
assert head(A) == swap(A, A)


def unfold(t, n):
    # A separate contraction only at each selected A. Keep the frame literal.
    if n == 0:
        return t
    u = head(t)
    assert u == swap(A, A)
    return swap(unfold(A, n-1), unfold(A, n-1))


def choose(t, word):
    # Actual head contractions, followed by reductions at disjoint slots.
    if not word:
        assert t == "z"
        return t
    assert isapp(t) and t[0] == F
    a = head(t)
    assert a == swap(t[1], A)
    if word[0]:
        for _ in range(11):
            a = head(a)
        assert a == swap(A, t[1])
    p, q = (right, left) if word[0] else (left, right)
    chosen = choose(follow(a, p), word[1:])
    other = unfold(follow(a, q), len(word)-1)
    return replace(replace(a, p, chosen), q, other)


def level(n):
    t = "z"
    for _ in range(n):
        t = ap(F, t)
    actual = unfold(A, n)
    locs = set()
    for word in product((0, 1), repeat=n):
        v = choose(t, word)
        pos = path(v, "z")
        assert pos == sum((right if b else left for b in word), ())
        assert follow(actual, pos) == A
        assert len(paths(v, "z")) == 1
        assert insert(v, {"z": A}) == actual
        assert replace(actual, pos, "z") == v
        assert pos not in locs
        locs.add(pos)
    assert all(i == j or i[:len(j)] != j for i in locs for j in locs)
    assert len(locs) == 2**n
    return dict(n=n, readings=len(locs), max_depth=max(map(len, locs)))


if __name__ == "__main__":
    print(json.dumps(dict(skeleton=skeleton(), levels=[level(i) for i in range(7)]),
                     sort_keys=True, indent=2))
