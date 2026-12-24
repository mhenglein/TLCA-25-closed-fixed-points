"""Finite challenges for route-c-trace-width.md. Pure beta with two reducers."""
from functools import lru_cache

import beta
import reference
from check import terms
from feedback_rows import apply, contract

I = beta.parse("λx.x")
K = beta.parse("λx y.x")
DELTA = beta.parse("λx.x x")
OMEGA = DELTA, DELTA
FIRST = beta.parse("λa b c.a")
SECOND = beta.parse("λa b c.b")
ZERO = beta.parse("λa b.a")


def succ(n):
    return (((0, beta.lift(n, 2)),),)


def triple(i, value, side):
    return (apply(0, *(beta.lift(t, 1) for t in (i, value, side))),)


def driver(side):
    # lambda d n u. d d (succ n) <n, u second, side>
    return (((apply(2, 2, succ(1), triple(1, (0, SECOND), side)),),),)


def layer(t, side):
    d = driver(side)
    return apply(d, d, succ(ZERO), triple(ZERO, t, side))


@lru_cache(maxsize=2048)
def inline(t, env, depth=0):
    if isinstance(t, int):
        if t < depth:
            return t
        j = t - depth
        if j >= len(env):
            return t - len(env)
        return beta.lift(inline(*env[j]), depth)
    return tuple(inline(s, env, depth + beta.lam(t)) for s in t)


def visits(t, limit):
    # No sharing. Timestamp push, pop and slot. Snapshot after inlining.
    env, stack = (), []
    done = []
    for time in range(1, limit+1):
        if beta.app(t):
            stack.append((time, t[0], t[1], env))
            t = t[0]
        elif beta.lam(t):
            if not stack:
                break
            start, f, arg, saved = stack.pop()
            done.append((start, time, len(stack), inline(f, saved), inline(arg, saved)))
            env = ((arg, saved),) + env
            t = t[0]
        elif t < len(env):
            t, env = env[t]
        else:
            break
    return sorted(done)


def head(t, engine, fuel=300):
    seen = set()
    for _ in range(fuel):
        if t in seen:
            return None  # Deterministic head loop.
        seen.add(t)
        f, p = t, ()
        while beta.app(f):
            f, p = f[0], p + (0,)
        if not p or not beta.lam(f):
            return t
        # A wrapper keeps the one free name rigid in the named reducer.
        t = contract(engine, (t,), (0,) + p[1:])[0]
    raise AssertionError("head fuel")


def layers():
    tests = 0
    for side in (K, OMEGA):
        for depth in (1, 2, 4):
            t = 0
            for _ in range(depth):
                t = layer(t, side)
            for pick in (0, 3, 7):
                path = t
                for level in range(depth):
                    # At deeper choices first reduce just the previously selected field.
                    start = 1
                    if level:
                        for _ in range(200):
                            if path == expected:
                                break
                            a, pos = path, ()
                            while beta.app(a):
                                a, pos = a[0], pos + (0,)
                            v = contract(beta.steps, (path,), (0,) + pos[1:])[0]
                            assert v == contract(reference.steps, (path,), (0,) + pos[1:])[0]
                            path = v
                        assert path == expected
                    expected = 0
                    for _ in range(depth-level-1):
                        expected = layer(expected, side)
                    inline.cache_clear()
                    pushes = [p for p in visits(path, 100) if p[2] == 0][:8]
                    assert len(pushes) == 8
                    n = ZERO
                    seen = set()
                    for i, (s, end, _, _, u) in enumerate(pushes):
                        assert s == start and end-s+1 == i+6
                        start = end+1
                        for engine in beta.steps, reference.steps:
                            assert head((u, FIRST), engine) == n
                        assert n not in seen
                        seen.add(n)
                        n = succ(n)
                        tests += 1
                    path = pushes[pick][4], SECOND
                assert head(path, beta.steps) == head(path, reference.steps) == 0
    print(tests, "counter pushes with distinct first projections and terminal recovery")


def data():
    # A finite term can lose a short push. Equal records need not be equal events.
    assert visits((I, I), 6) == [(1, 2, 0, I, I)]
    assert visits(I, 6) == []
    inline.cache_clear()
    pushes = visits(OMEGA, 120)
    assert len(pushes) >= 10 and all(p[2:] == (0, DELTA, DELTA) for p in pushes)
    assert len(set(p[:2] for p in pushes)) == len(pushes)
    assert contract(beta.steps, OMEGA) == contract(reference.steps, OMEGA) == OMEGA
    assert pushes[0][1] == 2 and pushes[1][1]-pushes[1][0]+1 == 3
    print(len(pushes), "equal records at distinct visits, first push can disappear")


def check_two_axes():
    # T is open in x=0 and y=1. Compare both fillings leaving one name.
    def subst_y(t, c, d=0):
        if isinstance(t, int):
            return c if t == d+1 else t
        return tuple(subst_y(u, c, d + beta.lam(t)) for u in t)

    total = hit = loops = 0
    for n in range(1, 8):
        for t in terms(n, 2):
            for c in (I, K, OMEGA):
                pair = subst_y(t, c), beta.subst(t, c)
                result = []
                for v in pair:
                    result.append(head(v, beta.steps, 60))
                loops += None in result
                if 0 in result:
                    assert [head(v, reference.steps, 60) for v in pair] == result
                    assert result.count(0) == 1
                    hit += 1
                total += 1
    print(total, "two-axis tests,", hit, "single-axis successes,", loops, "with head loops")


def numeral(t, engine):
    # The head step exposes only the first Scott constructor.
    v = head((t, FIRST), engine)
    for _ in range(24):
        step = next(engine(v), None)
        if step is None:
            return v
        v = step[1]
    raise AssertionError("numeral budget")


def transfers():
    # Project actual visits along disjoint identity deletions. Compare
    # every qualifying event in order, not merely the set of records.
    tests = 0
    for side in (K, OMEGA):
        v = layer(I, side)
        for mask in range(1, 16):
            raw = [driver(side), driver(side), succ(ZERO), triple(ZERO, I, side)]
            for j in range(4):
                if mask & (1 << j):
                    raw[j] = I, raw[j]
            u = apply(*raw)

            def strip(t):
                if not beta.app(t):
                    return t
                if t[0] == I:
                    assert contract(reference.steps, t) == contract(beta.steps, t)
                    return t[1]
                return strip(t[0]), strip(t[1])

            assert strip(u) == v
            inline.cache_clear()
            old = [p for p in visits(u, 125) if p[2] == 0][:8]
            new = [p for p in visits(v, 125) if p[2] == 0][:8]
            assert len(old) == len(new) == 8
            for src, dst in zip(old, new):
                a, b = src[:2]
                c, d = dst[:2]
                assert c <= a <= 4*c and d <= b <= 4*d
                assert d-c+1 <= b-a+1 <= 4*(d-c+1)
                for engine in beta.steps, reference.steps:
                    assert numeral(src[4], engine) == numeral(dst[4], engine)
                tests += 1
    print(tests, "ordered push pairs under identity deletions")


if __name__ == "__main__":
    data()
    layers()
    check_two_axes()
    transfers()
