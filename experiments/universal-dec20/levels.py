"""Bounded tests for the path theorem at the nested fixed answers.

Finite guarded selector in the printer. The independent small algebra
keeps arbitrary forks in the intermediate states. A missing witness in
a bounded universe is UNKNOWN. No lambda inequality is decided by search.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from cuts import I, O, app, lam
from frames import (K, field, head, normal, numeral, op, shift, spine,
                    stage, stats, succ, tail)
from interval import check_stops, choice, half, kappa, other, qcode, seed_parts

counts = Counter()


def table(t, entries):
    # Index k chooses item k using k+1 identity operands and a sentinel.
    cont = I
    for result in reversed([I] + entries):
        cont = lam(1, app(0, K, cont, result))
    return app(t, cont, lam(1, other))


def label(t):
    return table(t, [I]*3 + [K]*3)


def seed(p, q, tag):
    _, r = seed_parts(p, q)
    v = lam(3, (0, app(2, 2, shift(tag, 3), shift(r, 3), qcode)))
    return v, r


def printed(p, q, t, front):
    if front:
        return app(t, I, half, half, p, q, label(t), label(t))
    thunks = []
    for tag in [I, None, label(t)]:
        if tag is None:
            body = app(t, I, choice, choice, op(p, q))
        else:
            v, r = seed(p, q, tag)
            body = app(t, I, v, v, tag, r, qcode)
        thunks.append(lam(6, shift(body, 6)))
    return app(table(t, [lam(3, 2-j % 3) for j in range(6)]),
               *thunks, *(6*[I]))


def installed():
    p, q, r, t, w, v = 5, 4, 3, 2, 1, 0
    child = app(p, p, q, r, succ(t), w, tail(p, q, r, succ(t)))
    f = lam(6, stage(p, q, r, t, printed(p, q, t, True), (child, v)))
    p, q, r, t = 3, 2, 1, 0
    g = lam(4, (stage(p, q, r, succ(t), printed(p, q, t, False)),
                tail(p, q, r, t)))
    return f, g


def check_installation():
    f, g = installed()
    assert normal(f) and normal(g)
    for index in range(6):
        t = numeral(index)
        a = label(t)
        assert head(a, 1 + 4*(index+1) + 4) == (I if index < 3 else K)
        nxt = app(half, half, f, g, (a, kappa), (a, kappa))
        check_stops(printed(f, g, t, True), field(f, g, nxt))
        if index % 3 == 1:
            x = app(choice, choice, op(f, g))
        else:
            tag = I if index % 3 == 0 else a
            v, r = seed(f, g, tag)
            x = app(v, v, tag, r, qcode)
        raw = printed(f, g, t, False)
        if index % 3 == 2:
            # The changing tag may still be reducible inside the seed.
            # The literal three binders and variable head suffice.
            for _ in range(84):
                if raw == x:
                    break
                h, args = spine(raw)
                if len(args) == 5:
                    if args[0] != I:
                        assert args[0] == v
                        assert spine(v[0][0][0])[0] == 0
                        assert len(half[0][0][0]) == 1
                        counts["nonnormal_guard"] += 1
                elif len(args) == 2:
                    assert args[0] == I
                raw = head(raw, 1)
            else:
                raise AssertionError("UNKNOWN: guarded seed")
        check_stops(raw, field(f, g, x))
        counts["raw"] += 2
    # Arbitrary, including divergent, tags at the bare seed.
    for tag in (I, K, O, (O, O), 0):
        v, r = seed(f, g, tag)
        x = app(v, v, tag, r, qcode)
        check_stops(x, field(f, g, x))
        counts["bare_seeds"] += 1


def closure(word, limit, parallel=True, translate=True):
    """Calculate the interval table from concatenation, lifting and M."""
    ids = {(a, a) for a in range(limit+1)}
    n = len(word)
    d = {(i, i): ids for i in range(n+1)}
    for length in range(1, n+1):
        for i in range(n+1-length):
            j = i+length
            rel = set(ids)
            if length == 1:
                rel.update(word[i])
            for k in range(i+1, j):
                rel.update((x, z) for x, y in d[i, k] for t, z in d[k, j] if y == t)
            while True:
                olds = set(rel)
                if translate:
                    rel.update((x+1, y+1) for x, y in olds if max(x, y) < limit)
                if parallel:
                    rel.update((x, y) for x, a in olds for b, y in olds if a == b == 0)
                if rel == olds:
                    break
            d[i, j] = rel
    return d[0, n]


# Independent model of one zero, unary constructors and binary forks.
Z = ()
def unary(t):
    return (t,)


def pair(a, b):
    if a == Z:
        return b
    if b == Z:
        return a
    return (a, b)


def chain(n):
    t = Z
    for _ in range(n):
        t = unary(t)
    return t


@lru_cache(None)
def exact_size(k):
    if not k:
        return (Z,)
    rows = [unary(x) for x in exact_size(k-1)]
    for a in range(1, k-1):
        rows += [(x, y) for x in exact_size(a) for y in exact_size(k-1-a)]
    return tuple(rows)


@lru_cache(None)
def contexts(edges, cap):
    space = {t for n in range(cap+1) for t in exact_size(n)}
    r = {(x, x) for x in space} | {(chain(i), chain(j)) for i, j in edges}
    while True:
        old = set(r)
        for x, y in old:
            if unary(x) in space and unary(y) in space:
                r.add((unary(x), unary(y)))
            for a, b in old:
                m, n = pair(a, x), pair(b, y)
                if m in space and n in space:
                    r.add((m, n))
        if r == old:
            break
    return r


def compare():
    letters = (((0, 1),), ((1, 0),), ((0, 2),), ((2, 0),),
               ((1, 2),), ((2, 1),), ((2, 0), (0, 1)), ((0, 2), (1, 0)))
    endpoints = set(product(range(3), repeat=2))
    for length in range(1, 4):
        for word in product(letters, repeat=length):
            predicted = closure(word, 2+2*length) & endpoints
            actual = set()
            for i in range(3):
                reached = {chain(i)}
                for e in word:
                    reached = {b for a, b in contexts(e, 5) if a in reached}
                actual.update((i, j) for j in range(3) if chain(j) in reached)
            assert actual <= predicted
            counts["unknown_at_cap"] += len(predicted - actual)
            counts["witnessed"] += len(actual)
            counts["compared"] += len(endpoints)
            counts["words"] += 1
            counts["needs_M"] += int(predicted != (closure(word, 2+2*length, parallel=False) & endpoints))
            counts["needs_lift"] += int(predicted != (closure(word, 2+2*length, translate=False) & endpoints))
    for k in range(1, 6):
        for length in range(1, 6):
            limit = 3+k*length
            d = closure((((0, k),),)*length, limit)
            assert d == {(i, i+j*k) for i in range(limit+1) for j in range(length+1)
                         if i+j*k <= limit}
            counts["strides"] += 1
    # One simultaneous birth and deletion genuinely needs M.
    word = (((0, 2), (1, 0)),)
    assert (1, 2) in closure(word, 4)
    assert (1, 2) not in closure(word, 4, parallel=False)
    # The same birth and deletion at separate positions can use a lift.
    assert (1, 2) in closure((((0, 2),), ((1, 0),)), 4, parallel=False)


if __name__ == "__main__":
    check_installation()
    compare()
    print("beta", stats["beta_steps"])
    print(dict(sorted(counts.items())))
