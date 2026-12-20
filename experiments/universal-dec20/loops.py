"""Local tests of §6, including reductions under partial state binders.

Syntax uses replay.py. Negative integers are free names. No equality
decision is used. All bounds concern the checks, not the statement.
"""
from collections import Counter
from itertools import product

from replay import app, at, cuts, lam, nodes, replace, shift, step
from readers import I, K, X, Y, is_lam, is_app


def chain(t, args):
    for a in args:
        t = app(t, a)
    return t


def bind(t, count):
    for _ in range(count):
        t = lam(t)
    return t


def split(t):
    args = []
    while is_app(t):
        t, a = t
        args.append(a)
    return t, tuple(reversed(args))


def strip(t):
    n = 0
    while is_lam(t):
        n += 1
        t = t[0]
    return n, t


def half(k, updates):
    return bind(chain(k, (k, *updates)), k+1)


def fire(t, args, depth=0):
    """Simultaneous substitution for the last len(args) enclosing names."""
    if isinstance(t, int):
        if t < depth:
            return t
        if t-depth < len(args):
            return shift(args[-1-(t-depth)], depth)
        return t-len(args)
    return tuple(fire(s, args, depth+is_lam(t)) for s in t)


def read(t):
    """Infer arities, rigid halves, state, extra list and central redex."""
    fun, args = split(t)
    p, body = strip(fun)
    name, params = split(body)
    assert p > 0 and len(args) >= p
    if isinstance(name, int):
        k = p-1
        h = len(params)-p
        assert name == k and params[0] == k and h >= 0
        other = args[0]
        q, rhs = strip(other)
        given, vals = split(rhs)
        assert p == q and name == given and vals[0] == k and len(vals) == len(params)
        return k, h, (fun, other), args[1:p], args[p:], (0,)*(len(args)-1)

    k, h, halves, us, vs, where = read(body)
    assert p <= k
    # All generators here use negative integers for exterior names.
    def put(s):
        return fire(s, args[:p])
    assert tuple(map(put, halves)) == halves
    path = (0,)*(len(args)+p)+where
    return k, h, halves, tuple(map(put, us)), tuple(map(put, vs))+args[p:], path


def steps(t):
    for p in nodes(t):
        u = at(t, p)
        if is_app(u) and is_lam(u[0]):
            yield p


def normal(t):
    # Only called on the finite strongly normalizing data of this test.
    for _ in range(64):
        p = next(steps(t), None)
        if p is None:
            return t
        t = step(t, p)
    raise AssertionError("data normalization UNKNOWN at 64")


def canonical(t):
    k, h, (a, b), us, vs, centre = read(t)
    assert normal(a) == normal(b)
    return k, h, normal(b), tuple(map(normal, us)), tuple(map(normal, vs)), centre


def advance(k, h, r, us, vs):
    _, body = strip(r)
    _, payloads = split(body)
    if not payloads:
        raise AssertionError("missing d")
    updates = tuple(normal(fire(v, (r, *us))) for v in payloads[1:])
    assert len(updates) == k+h
    return k, h, r, updates[:k], updates[k:]+vs


def local(t, depth):
    seen = {t}
    front = {t}
    stats = Counter()
    for _ in range(depth):
        nxt = set()
        for m in front:
            *info, centre = canonical(m)
            for p in steps(m):
                n = step(m, p)
                turn = centre == p
                wanted = advance(*info) if turn else tuple(info)
                assert canonical(n)[:-1] == wanted, (m, p, n, wanted)
                stats["central" if turn else "other"] += 1
                if n not in seen:
                    nxt.add(n)
            if len(centre) > len(split(m)[1]):
                stats["nested sources"] += 1
        seen.update(nxt)
        front = nxt
    stats["terms"] = len(seen)
    return stats


def local_tests():
    # Direct, permuted, duplicated, erasing, self-referential and
    # under-binder updates. Some use an exterior parameter.
    cases = [
        (0, (), (), ()), (0, (0,), (), (K,)),
        (1, (0,), (I,), ()), (1, (1, 0), (X,), (I,)),
        (2, (0, 1), (X, Y), ()), (2, (0, 1, I), (I, K), ()),
        (2, (0, 0, 1, 2), (X, Y), (K,)),
        (2, (app(I, 0), lam(2), app(lam(1), 1)), (Y, X), (app(I, I),)),
        (3, (0, 1, app(I, 2), app(2, 1)), (X, Y, I), (K,)),
    ]
    total = Counter()
    for k, updates, data, extra in cases:
        r = half(k, updates)
        t = chain(app(r, r), data+extra)
        total.update(local(t, 6))
    print("One-step comparisons to depth 6", len(cases), "cases", dict(total))


def wh(t):
    fun, args = split(t)
    assert is_lam(fun) and args
    return step(t, (0,)*(len(args)-1))


def masks():
    counts = Counter()
    for k, h in product(range(3), range(2)):
        r = half(k, tuple(range(k))+(-3,)*h)
        t = chain(app(r, r), (-4,)*k)
        for keep in cuts(t, False):
            m = replace(t, keep)
            # Also exercise blocked heads with pending arguments.
            for marker in (X, app(X, -5)):
                def fill(s):
                    if isinstance(s, int):
                        return marker if s == X else s
                    return tuple(map(fill, s))
                a = fill(m)
                for _ in range(3*(k+1)+1):
                    fun, args = split(a)
                    if fun == X:
                        counts["free head"] += 1
                        break
                    if (len(args) >= k+1 and fun == args[0] and
                            strip(fun)[0] == k+1 and
                            split(strip(fun)[1])[0] == k and
                            split(strip(fun)[1])[1][:1] == (k,)):
                        assert read(a)[:2] == (k, h)
                        counts["display"] += 1
                        break
                    a = wh(a)
                else:
                    raise AssertionError(("control UNKNOWN", a))
    print("All masks for k <= 2, h <= 1", dict(counts))


def controls():
    def call(u, v, emit):
        r = half(2, (0, 1)+((I,) if emit else ()))
        return chain(app(r, r), (u, v))

    for emit in (False, True):
        a, b = call(I, K, emit), call(K, I, emit)
        assert wh(wh(wh(a))) == (app(b, I) if emit else b)
        assert wh(wh(wh(b))) == (app(a, I) if emit else a)
        left, right = set(), set()
        for i in range(10):
            *_, us, vs, _ = canonical(a)
            *_, others, rest, _ = canonical(b)
            assert us[0] != others[0] and len(vs) == len(rest) == i*emit
            left.add((us, vs))
            right.add((others, rest))
            a, b = wh(wh(wh(a))), wh(wh(wh(b)))
        assert (left == right) if not emit else left.isdisjoint(right)
    # The two comparison answers agree on either axis only.
    a, b = -3, -4
    for x, y in product([X, a], [Y, b]):
        first = {(x, y), (a, b)}
        second = {(a, y), (x, b)}
        assert (first == second) == (x == a or y == b)
    print("Swap with and without emission and crossed pairs passed")


if __name__ == "__main__":
    controls()
    local_tests()
    masks()
