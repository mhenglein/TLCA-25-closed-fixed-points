"""Exercise protected residuals on a small two-pass decoder in pure beta."""
from dataclasses import dataclass, replace
from itertools import count
from random import Random

from beta import parse
import reference

I = "(λu.u)"
J = "(λu v.u v)"
C = "(λu v w.u w (v w))"
K = "(λu v.u)"
D = parse(f"λr q.q {J} {I} {I} {I} (q {J} {C} {K} {I} r (r r q))")
# Decoder test double. Two copies of x, with the last discarded by K.
Q = parse(f"λj c k i.k {I} (λu.{I}) (λe x a.a e (i {K} (a x) x))")
H = (D, D)
P = (H, Q)
assert not list(reference.steps(Q)) and not list(reference.steps(D))


@dataclass(frozen=True, slots=True)
class Node:
    tree: object
    weight: int
    # Generation on an application H or colour on a bare tag lambda.
    mark: int | None = None

    def plus(self, n):
        return replace(self, weight=self.weight+n)


def label(t, serial):
    w = next(serial)
    return Node(t if isinstance(t, int) else tuple(label(x, serial) for x in t),
                w, 0 if t == H else None)


def plain(t):
    return t.tree if isinstance(t.tree, int) else tuple(map(plain, t.tree))


def at(t, pos):
    for i in pos:
        t = t.tree[i]
    return t


def put(t, pos, val):
    if not pos:
        return val
    i, *tail = pos
    row = t.tree
    return replace(t, tree=row[:i]+(put(row[i], tail, val),)+row[i+1:])


def lift(t, n, k=0):
    a = t.tree
    if isinstance(a, int):
        return replace(t, tree=a+n) if a >= k else t
    return replace(t, tree=tuple(lift(x, n, k+(len(a)==1)) for x in a))


def subst(t, u, k=0):
    a = t.tree
    if isinstance(a, int):
        if a == k:
            return lift(u, k).plus(t.weight)
        return replace(t, tree=a-1) if a > k else t
    return replace(t, tree=tuple(subst(x, u, k+(len(a)==1)) for x in a))


def contract(t, pos):
    red = at(t, pos)
    f, x = red.tree
    result = subst(f.tree[0], x).plus(1+red.weight+f.weight)
    if red.mark is not None:
        assert plain(red) == H
        for path, shape, value in (((0,1,0,1), D, red.mark),
                                   ((0,1,1,0), H, red.mark+1)):
            node = at(result, path)
            assert plain(node) == shape
            result = put(result, path, replace(node, mark=value))
    return put(t, pos, result)


def target(n):
    u = P
    for _ in range(n):
        u = (((0, D), (0, u)),)
    return u


def run(n, rng, pre, check):
    t = label(P, count(1))
    end = target(n)
    fired = 0
    for step in range(400):
        raw = plain(t)
        if raw == end:
            for gen in range(n):
                assert at(t, (0,0,1)).mark == gen
                t = at(t, (0,1,1))
            assert plain(t) == P and at(t, (0,)).mark == n
            return t, fired
        named, _ = reference._named(raw, [], 0)
        paths = list(reference._paths(named))
        marks = [p for p in paths if at(t, p).mark is not None]
        # For a last duplicate the rightmost occurrence is discarded by K.
        if pre and step < n:
            pos = marks[0]
        elif rng is not None and len(marks) > 1 and not fired:
            pos = marks[-1]
            fired += 1
        elif rng is None:
            pos = paths[0]
        else:
            usable = [p for p in paths if p not in marks or at(t, p).mark < n]
            pos = rng.choice(usable)
        t = contract(t, pos)
        if check:
            expected = reference._debruijn(reference._contract(named, pos), [])
            assert plain(t) == expected
    raise AssertionError("step bound")


if __name__ == "__main__":
    rng = Random(472)
    total = copied = 0
    for n in range(1, 5):
        base, _ = run(n, None, False, True)
        for trial in range(24):
            tail, fired = run(n, rng, trial % 2, trial < 3)
            assert tail == base
            total += 1
            copied += fired
    assert copied > 0
    print(total, "full labelled tails agreed,", copied, "extra copied calls opened")
