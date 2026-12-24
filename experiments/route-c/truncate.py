"""Finite controls for route-c-truncate.md. Uses only local Python modules."""
from functools import lru_cache
from itertools import product

import beta
import reference
from feedback_rows import apply, contract

I = beta.parse("λx.x")
K = beta.parse("λx y.x")
DELTA = beta.parse("λx.x x")
OMEGA = DELTA, DELTA
D = beta.parse("λr x k.r r x k")


def trunc(t, h):
    for _ in range(h+1):
        if not beta.app(t):
            return False
        t = t[0]
    return t == OMEGA


def shorten(t, h):
    """Independent spine test at every position."""
    if isinstance(t, int):
        return
    head = t
    length = 0
    while beta.app(head):
        length += 1
        head = head[0]
    if head == DELTA and length == h+2:
        u = t
        for _ in range(h+1):
            u = u[0]
        if u[1] == DELTA:
            yield t[0]
    for i, sub in enumerate(t):
        for v in shorten(sub, h):
            yield t[:i] + (v,) + t[i+1:]


@lru_cache(None)
def rounds(t, h):
    if isinstance(t, int):
        return {t}
    if beta.lam(t):
        return {(b,) for b in rounds(t[0], h)}
    pairs = set(product(rounds(t[0], h), rounds(t[1], h)))
    out = set(pairs)
    if beta.lam(t[0]):
        out.update(beta.subst(f[0], x) for f, x in pairs)
    if trunc(t, h):
        out.update(f for f, x in pairs)
    return out


def develop(t, h):
    if isinstance(t, int):
        return t
    if beta.lam(t):
        return (develop(t[0], h),)
    f = develop(t[0], h)
    if trunc(t, h):
        return f
    x = develop(t[1], h)
    return beta.subst(f[0], x) if beta.lam(t[0]) else (f, x)


def triangle():
    total = 0
    for h in range(4):
        for a, b in product((I, K, OMEGA, (I, I), (I, DELTA)), repeat=2):
            z = apply(OMEGA, *([a]+[I]*(h-1) if h else []), b)
            for t in (z, (z, z), ((z,), b), (DELTA, z),
                      (apply(OMEGA, *([0]*h), z),),
                      (apply((DELTA, 0), *([z]+[0]*(h-1) if h else []), 0),)):
                one = set(beta.steps(t))
                assert one == set(reference.steps(t))
                targets = rounds(t, h)
                assert {v for _, v in one} | set(shorten(t, h)) <= targets
                star = develop(t, h)
                for u in targets:
                    assert star in rounds(u, h)
                total += len(targets)
            rounds.cache_clear()
    print(total, "parallel triangle instances, h=0..3")


def masks():
    # Replace disjoint subterms of delta with free heads under the binder.
    def variants(t, depth):
        yield t
        yield depth
        yield (depth, I)
        if beta.lam(t):
            for u in variants(t[0], depth+1):
                yield (u,)
        if beta.app(t):
            for u, v in product(*(variants(s, depth) for s in t)):
                yield u, v

    halves = set(variants(DELTA, 0))
    total = 0
    for f, x in product(halves, repeat=2):
        if (f, x) == OMEGA:
            continue
        t = f, x
        for _ in range(4):
            head, path = t, (0,)
            while beta.app(head):
                head, path = head[0], path + (0,)
            if head == 0:
                break
            assert beta.lam(head) and len(path) >= 2
            left = contract(beta.steps, (t,), path[:-1])
            assert left == contract(reference.steps, (t,), path[:-1])
            t = left[0]
        else:
            raise AssertionError((f, x))
        total += 1
    print(total, "damaged Omega heads")


def contains(t, v):
    return t == v or (not isinstance(t, int) and any(contains(s, v) for s in t))


def openings():
    for h in range(4):
        cap = apply(OMEGA, *([I]*h))
        gate = cap, K
        assert list(shorten(gate, h)) == [cap]
        assert list(shorten(gate, h+1)) == []

        def layer(t):
            return apply(D, D, t, cap)

        half = (layer((0, 0)),)
        point = half, half
        t = point
        for _ in range(4):
            assert not contains(t, K) and not list(shorten(t, h))
            u = develop(t, h)
            for engine in beta.steps, reference.steps:
                # Restore all newly developed D D calls, from inside out.
                def finish(v):
                    if v == (0, 0):
                        return v
                    if v == point:
                        return v
                    f, c = v
                    r, arg = f
                    assert c == cap
                    if r == (D, D):
                        return layer(finish(arg))
                    assert r == develop((D, D), h)
                    # Contract under any still open d by closing with a binder.
                    term = (apply(r, finish(arg), c),)
                    term = contract(engine, term, (0, 0))
                    return contract(engine, term, (0,))[0]
                # The last pair has two copies of a developed half.
                def repair(v):
                    if v == (develop(half, h),)*2:
                        return (finish(v[0][0]),), (finish(v[1][0]),)
                    return (v[0][0], repair(v[0][1])), v[1]
                assert finish(repair(u)) == layer(t)
            t = layer(t)
    print("4 opening waves per h, both beta reducers")


if __name__ == "__main__":
    masks()
    triangle()
    openings()
