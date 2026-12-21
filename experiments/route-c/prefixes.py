"""Falsification controls for route-c-prefixes.md. No external dependencies."""
from collections import Counter
from functools import lru_cache
from itertools import product

import beta
import reference
from feedback_rows import apply, contract

I = beta.parse("λx.x")
K = beta.parse("λx y.x")
DELTA = beta.parse("λx.x x")
OM = DELTA, DELTA
J = beta.parse("λx.x x x")
R = J, J


def width(t):
    """0 means a binder result or a free head."""
    if not beta.app(t):
        return 0
    while beta.app(t):
        t = t[0]
    count = 0
    while beta.lam(t):
        t = t[0]
        count += 1
    return count


def headed(t):
    while beta.app(t):
        t = t[0]
    return t == 0


@lru_cache(maxsize=6000)
def edges(t):
    # At most the single free letter 0. Close it for the named reducer.
    direct = set(beta.steps(t))
    check = {(p[1:], u[0]) for p, u in reference.steps((t,))}
    assert direct == check
    return {u for p, u in direct}


@lru_cache(maxsize=3000)
def cone(t):
    todo = [t]
    seen = {t}
    for v in todo:
        for u in edges(v) - seen:
            if len(seen) >= 80 or beta.size(u) > 85:
                return None
            todo.append(u)
            seen.add(u)
    return frozenset(seen)


def small(group, k):
    return all(0 < width(u) < k for u in group)


def contexts():
    # A single external letter with zero, one or several uses.
    pool = {0, I, K, DELTA, OM, (OM, 0), (0, 0)}
    for t, u in product(pool, repeat=2):
        for v in (t, (t, u), ((t,), u), (DELTA, t)):
            yield v
            yield v, I
            yield OM, v
            yield (K, v), 0
            yield (I, v), u
            yield ((0, v), u), 0
            # The external letter shifts under a lambda.
            yield ((beta.lift(v, 1),), u)


def substitution():
    counts = Counter()
    for k in (2, 3, 5):
        big = 0
        for _ in range(k):
            big = (big,)
        mark = big, I
        assert width(mark) == k
        for t in sorted(set(contexts()), key=str):
            group = cone(t)
            if group is None:
                counts["unknown contexts"] += 1
                continue
            for v in (I, K, DELTA, OM, (K, OM), mark):
                # Compute substitution with both engines at a closed root.
                filled = beta.subst(t, v)
                assert filled == contract(reference.steps, ((t,), v))
                result = cone(filled)
                if result is None:
                    counts["unknown fillings"] += 1
                    continue
                if small(group, k):
                    assert small(result, k)
                    counts["stable"] += 1
                elif small(result, k):
                    assert any(map(headed, group))
                    assert v != mark
                    counts["exposed letter"] += 1
                if v == mark and small(result, k):
                    assert small(group, k)
                    counts["marked"] += 1
    assert min(counts[name] for name in ("stable", "exposed letter", "marked")) > 0
    print(dict(counts))


def erase(t, k, length):
    """Sampled open rule, guarded by exact cones at application nodes."""
    if not beta.app(t):
        return set()
    a, b = t
    out = {(v, b) for v in erase(a, k, length)} | {(a, v) for v in erase(b, k, length)}
    args = []
    while len(args) < length:
        if not beta.app(t):
            return out
        t, x = t
        args.append(x)
    group = cone(t)
    if group and small(group, k):
        out.add(apply(OM, *reversed(args)))
    return out


def peaks():
    count = Counter()
    for k, length in product((2, 3), (1, 2, 3)):
        def rule(v):
            return erase(v, k, length)

        @lru_cache(maxsize=256)
        def ends(u):
            seen = {u}
            for _ in range(3):
                seen |= {w for z in seen for w in edges(z) | rule(z)}
            return seen

        prefix = (OM, (I, I)), K
        for p, q in product((OM, prefix, (I, OM), (K, OM)), (I, (I, I), prefix)):
            a = apply(p, *([I]*(length-1)), q)
            for t in (a, (a, a), (DELTA, a), ((K, I), a), (a, 0), apply(a, I, K)):
                for x in rule(t) - {t}:
                    for y in edges(t) | rule(t):
                        assert ends(x) & ends(y)
                        count[length] += 1
        ends.cache_clear()
    assert all(count[n] > 0 for n in (1, 2, 3))
    print(dict(count), "joining peaks by retained length")


def controls():
    # The current head and the deterministic path both miss hidden width.
    # (lambda r.(I (lambda s.Omega))) I I diverges at small head steps.
    t = apply(((I, (OM,)),), I, I)
    for engine in beta.steps, reference.steps:
        u = t
        for path in ((0,), (0,), ()):
            assert width(u) == 1
            u = contract(engine, u, path)
        assert u == OM
        assert width(contract(engine, t, (0, 0, 0))) == 2
    assert not small(cone(t), 2)
    assert small(cone(t), 3)
    # All divergent prefixes would allow a rule across the identity seed.
    half = beta.parse("λv d f.f (v v (λx.x) (λx.x))")
    seed = half, half
    original = apply(seed, I, I)
    reading = beta.parse("λz.(λd f.f z) (λx.x) (λx.x)")
    for engine in beta.steps, reference.steps:
        u = original
        for path in ((0, 0), (0,), (), ()):
            u = contract(engine, u, path)
        assert u == original and width(original) == 3
        v = reading
        for path in ((0, 0), (0,), (0,)):
            v = contract(engine, v, path)
        assert v == I
    # Infinitely growing J J prefixes have one leading binder at each step.
    for n in range(8):
        u = apply(R, *([J]*n))
        assert edges(u) == {apply(u, J)} and width(u) == 1
    print("hidden width, exposed seed and eight growing prefixes")


if __name__ == "__main__":
    controls()
    substitution()
    peaks()
