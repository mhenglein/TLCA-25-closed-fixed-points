"""Finite checks of §14. Direct substitutions, marked cuts, and controls.

No β-equality solver. Failure of a bounded search would be UNKNOWN.
The arbitrary contexts test the syntactic identities only.
"""
from collections import Counter
from itertools import product
from math import isqrt

from one_history import I, K, abstract, beta, change, omega, spine, stats
from readers import is_lam
from replay import app, at, lam, nodes
from words import development

x, y, z, h = -1, -2, -4, -5
counts = Counter()


def develop(t):
    # Independently fire just the initially present redexes, inside first.
    positions = [p for p in nodes(t) if isinstance(at(t, p), tuple)
                 and len(at(t, p)) == 2 and is_lam(at(t, p+(0,)))]
    expected = development(t)
    for p in sorted(positions, key=len, reverse=True):
        t = beta(t, p)
    assert t == expected
    counts["developments"] += 1
    return expected


def rounds(t, b):
    for _ in range(b):
        t = develop(t)
    return t


def encode(t):
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return lam(encode(t[0]))
    return spine(h, encode(t[0]), encode(t[1]))


def delay(t, b):
    code = lam(abstract(encode(t), h))
    out = spine(*([I]*(b+1)), code, I)
    counts["delayed representatives"] += 1
    return out


def restore(t, p, target):
    if isinstance(target, int):
        return t
    if len(target) == 1:
        return restore(t, p+(0,), target[0])
    t = beta(t, p+(0,))
    t = restore(t, p+(0,), target[0])
    return restore(t, p+(1,), target[1])


def read_in(t, template, sources):
    # Decode in the chosen positions only, even under a binder.
    for p in nodes(template):
        name = at(template, p)
        if name in sources:
            t = beta(t, p+(0,))
            t = beta(t, p)
            t = restore(t, p, sources[name])
            assert at(t, p) == sources[name]
            counts["restored sites"] += 1
    assert t == change(template, sources)


def shapes(n, depth=0):
    if n == 1:
        yield from (x, y, *range(depth))
    else:
        for a in shapes(n-1, depth+1):
            yield lam(a)
        for i in range(1, n-1):
            for a in shapes(i, depth):
                for b in shapes(n-i-1, depth):
                    yield app(a, b)


def check_delay():
    for b in range(4):
        for left, right in [(I, omega), (app(I, I), lam(app(0, I))), (omega, K)]:
            originals = {x: left, y: right}
            delays = {i: delay(t, b) for i,t in originals.items()}
            after = {i: rounds(t, b) for i,t in delays.items()}
            for n in range(1, 6):
                for t in shapes(n):
                    d = rounds(t, b)
                    actual = rounds(change(t, delays), b)
                    assert actual == change(d, after)
                    read_in(actual, d, originals)
                    counts["template checks"] += 1
    # A binder can create a new crossing. An application can be advanced
    # beyond a desired literal spelling. These two defects are independent.
    t = app(x, I)
    assert develop(change(t, {x:I})) == I != change(develop(t), {x:I})
    t = app(I, I)
    assert develop(t) == I != t
    counts["early exposure controls"] += 2


def compose(cs, Y, X, left):
    t = X
    for c in reversed(cs):
        t = change(c, {x:t if left else Y, y:Y if left else t, z:t})
    return t


def check_cut(cs, X, b, l):
    Y = delay(X, b)
    T = {}
    for i in range(l):
        T[-10-i] = compose(cs[i+1:], Y, X, True)
    A = compose(cs[l:], Y, X, True)
    B = X
    for i in reversed(range(l)):
        suffix = compose(cs[i+1:l], Y, X, False)
        A = change(cs[i], {x:-10-i, y:Y, z:A})
        B = change(cs[i], {x:-10-i, y:suffix, z:B})
    assert change(A, T) == compose(cs, Y, X, True)
    right = compose(cs[:l], Y, X, False)
    assert change(B, {v:Y for v in T}) == right
    here = rounds(B, b)
    result = rounds(right, b)
    assert result == change(here, {v:rounds(Y, b) for v in T})
    read_in(result, here, {v:X for v in T})
    counts["aligned prefix checks"] += 1


def controls():
    # Trial templates exercising all three lists including duplication
    # and erasure. No closed agreement is presumed here.
    first = lam(spine(0, x, y, z))
    other = app(lam(spine(0, 0, x, y)), z)
    drop = app(lam(z), app(x, y))
    for n in range(1, 4):
        for cs in product((first, other, drop), repeat=n):
            for l in range(1, n+1):
                check_cut(cs, app(I, I), 1, l)
    # Positive-price test valid at all closed terms. The two operators
    # C(t,Y,t) and C(Y,t,t) both act as identity, with C = (λa.z)(x y).
    for X in (I, K, omega, app(I, I)):
        Y = delay(X, 1)
        for n in range(1, 7):
            for left in (False, True):
                actual = compose([drop]*n, Y, X, left)
                assert actual != X and develop(actual) == develop(X)
                counts["return controls"] += 1


def history():
    # A reduces to Ω A. Each root step at A adds one Ω and the residual
    # (I A) wrapper must be removed to expose a layer on the X side.
    d = lam(app(omega, app(0, 0)))
    A = app(d, d)
    X = app(I, A)
    assert beta(X, ()) == A
    assert beta(A, ()) == app(omega, A)
    assert beta(develop(X), (0,)) == develop(X)
    target, source = A, X
    for i in range(1, 18):
        target = beta(target, (1,)*(i-1))
        source = app(omega, source)
        assert beta(source, (1,)*i) == target
        assert all(at(target, p) != I for p in nodes(target))
        assert at(source, (1,)*i) == X
        counts["positive history prices"] += 1


def prices():
    # One abstract extremal profile. No realization in λβ is assumed.
    # Use CEILING square root including at n = 0.
    r = [0] + [1+isqrt(n-1) for n in range(1, 513)]
    for n in range(1, len(r)):
        for k in range(1, len(r)):
            l = min(n, k)
            assert r[n] <= max(r[n-1], l, 1+r[n-l])
            assert r[n] <= k-1+(n+k-1)//k
            counts["recurrence checks"] += 1
    # Putting b outside the first maximum would admit a linear profile.
    n, k = 16, 4
    assert n <= 1+max(n-1, k-1, n-k)
    assert n > max(n-1, k, 1+n-k)
    assert n > k-1+(n+k-1)//k


if __name__ == "__main__":
    check_delay()
    controls()
    history()
    prices()
    print(dict(sorted(counts.items())), dict(stats))
