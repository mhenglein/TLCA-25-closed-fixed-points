"""Bounded checks of the self-application construction in §§125–127.

The unshared evaluation uses literal node positions. Missing a budget is
UNKNOWN. These tests exercise the needed traversal, not the general decision
on all periodic pairs. No β-equality search oracle is used.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from cuts import I, D, O, app, lam, visits
from frames import C, J, K, head, normal, normalize, stats
from replay import nodes, shift, graft
from state_calls import Calls, code, leaf

A = lam(3, app(1, J, I, I, I, app(1, J, C, K, I)))
KEY = lam(3, 1)
GET = lam(3, 0)
CAP = 10000
counts = Counter()


def send(p, x, driver=A):
    return (app(0, driver, shift(p, 1), shift(x, 1)),)


M = lam(3, send(1, (2, 0)))


# Use K on an entire constant branch and allow literal S,K,I.
def lower(t):
    if isinstance(t, tuple):
        return lower(t[0]), lower(t[1])
    if isinstance(t, int):
        assert t > 0
        return t-1
    return t


def used(t):
    if isinstance(t, tuple):
        return used(t[0]) or used(t[1])
    return t == 0


def abstract(t):
    if not used(t):
        return "K", lower(t)
    if t == 0:
        return "I"
    return app("S", abstract(t[0]), abstract(t[1]))


def ski(t):
    if t == C:
        return "S"
    if t == K:
        return "K"
    if t == I:
        return "I"
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return abstract(ski(t[0]))
    return ski(t[0]), ski(t[1])


def translate(t):
    if isinstance(t, tuple):
        return translate(t[0]), translate(t[1])
    return {"S": C, "K": K, "I": I}[t]


def tag(r):
    return code((ski(M), r))


@lru_cache(None)
def trees(n):
    if not n:
        return ("S", "K", "I")
    return tuple(t for i in range(n)
                 for t in product(trees(i), trees(n-1-i)))


def scan(t, target):
    seen = set()
    for length, event in enumerate(visits(t, CAP), 1):
        seen.add(event.pos)
    assert event.kind in {"head", "display"}, "UNKNOWN visit cap"
    assert event.kind == target
    counts["visits"] += length
    return seen


def demanded():
    # Here the opaque leaf -1 is never visited. The binder is the output.
    for n in range(4):
        for r in trees(n):
            term = (D, send(tag(r), -1))
            want = set(nodes(term)) - {(1, 0, 1)}
            assert want == scan(term, "display")
            counts["programs"] += 1
            counts["sites"] += len(want)
    t = D, send(tag("I"), I)
    for p in nodes(t):
        # A negative index represents a rigid unbound name in visits.
        k = p[:3] == (1, 0, 1)
        scan(graft(t, p, -1), "display" if k else "head")
        counts["untouched_masks" if k else "blocked_masks"] += 1


def read_back(p, x):
    m = Calls()
    h, args = m.wh(leaf((D, send(p, x))), [leaf(-1)])
    assert h == -1 and len(args) == 3
    assert m.reify(args[0]) == A
    assert m.reify(args[1]) == p
    y = m.reify(args[2])
    counts["open_steps"] += 1
    return y


def rotations():
    for n in range(1, 6):
        ring = [lam(n, n-i-1) for i in range(n)]
        update = lam(1, app(0, *(ring[1:]+ring[:1])))
        p = tag(ski(update))
        for x, y in zip(ring, ring[1:]+ring[:1]):
            assert read_back(p, x) == y
            counts["proper_edges" if n > 1 else "fixed_edges"] += 1
    p = tag(ski(lam(1, I)))
    assert read_back(p, K) == read_back(p, I) == I
    counts["entry_times"] += 2


def controls():
    assert normal(M) and normalize(translate(ski(M)), 800) == M
    p, q = tag("I"), tag(("I", "I"))
    assert normal(p) and normal(q) and p != q
    assert read_back(p, K) == read_back(q, K) == K

    for x in (I, K, O, (I, O)):
        z = send(p, x)
        assert head((z, KEY), 4) == p
        assert head((z, GET), 4) == x
        counts["keys"] += 2

    # All three malformed objects pass an actual equation. H reaches its
    # argument on one operand, but that operand fails the bare-name check.
    h = lam(1, (0, lam(3, 3)))
    z = send(p, O)
    assert head((h, z), 5) == z
    assert normal(h) and h != D
    fake = lam(6, app(0, 5, 2, 1))
    w = send(I, O, fake)
    assert head((D, w), 8) == w
    assert normal(fake) and fake != A

    # Non-tree p. First traversal erases to I, second to the raw constructor.
    emit = lam(2, send(1, 0))
    bad = lam(4, app(1, I, K, I, emit))
    assert normal(bad) and read_back(bad, K) == K
    counts["malformed_successes"] += 3

    # The two copies are deliberately different before reduction. The
    # payload can use the local d. Losing it by erasure is allowed.
    dep = (app(0, A, q, app(K, I, 0)),)
    assert head(dep, 2, (0, 1)) == send(q, I)
    assert read_back(q, I) == I
    counts["bound_payloads"] += 1


if __name__ == "__main__":
    controls()
    rotations()
    demanded()
    print(dict(sorted(counts.items())), dict(stats))
