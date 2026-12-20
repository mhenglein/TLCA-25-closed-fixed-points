"""Closed tests for local wrapper equations. No exhaustive search for fixed points.

Two bounded checks are separate. The first computes all parallel moves on
small marked terms. The second uses ordinary beta only, counting supplied
parameter visits by a deterministic weak-head run.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from replay import app, lam, substitute

P, Z, MARK = -1, -2, -3
I = lam(0)
K = lam(lam(1))
delta = lam(app(0, 0))
omega = app(delta, delta)


def is_binder(t):
    return isinstance(t, tuple) and len(t) == 1


def is_mark(t):
    return isinstance(t, tuple) and len(t) == 2 and t[0] == MARK


def mark(t):
    return app(MARK, t)


@lru_cache(maxsize=16384)
def parallel(t):
    if isinstance(t, int):
        return frozenset((t,))
    if is_binder(t):
        return frozenset(map(lam, parallel(t[0])))
    f, a = t
    pairs = product(parallel(f), parallel(a))
    answers = set()
    for g, b in pairs:
        answers.add(app(g, b))
        if is_binder(f):
            answers.add(substitute(g[0], b))
        elif is_mark(f):
            answers.add(mark(app(g[1], b)))
    return frozenset(answers)


def development(t):
    if isinstance(t, int):
        return t
    if is_binder(t):
        return lam(development(t[0]))
    if is_mark(t):
        return mark(development(t[1]))
    f, a = t
    x, y = development(f), development(a)
    if is_binder(f):
        return substitute(x[0], y)
    if is_mark(f):
        return mark(app(x[1], y))
    return app(x, y)


def terms(size, depth=0):
    if size == 1:
        yield Z
        yield from range(depth)
    else:
        for a in terms(size-1, depth):
            yield mark(a)
        for b in terms(size-1, depth+1):
            yield lam(b)
        for n in range(1, size-1):
            for a in terms(n, depth):
                for b in terms(size-n-1, depth):
                    yield app(a, b)


def triangles():
    count = branches = 0
    for n in range(1, 9):
        for t in terms(n):
            goal = development(t)
            count += 1
            for u in parallel(t):
                branches += 1
                assert goal in parallel(u)
    print("Marked terms through size 8", count, "parallel branches", branches)


def substitute_free(t, z, replacement):
    # All replacements here are closed except for explicitly negative names.
    if isinstance(t, int):
        return replacement if t == z else t
    return tuple(substitute_free(child, z, replacement) for child in t)


def query(t, value, fuel=100):
    """Use the value at a head P. No mark syntax or parallel moves here."""
    pending = []
    calls = 0
    for _ in range(fuel):
        if t == P:
            calls += 1
            t = value
        elif isinstance(t, int):
            if pending:
                return None
            return t, calls
        elif is_binder(t):
            if not pending:
                return "binder", calls
            t = substitute(t[0], pending.pop())
        else:
            pending.append(t[1])
            t = t[0]
    return None


def words():
    # All wrappers restore z at parameter I. The unused P in the second
    # one is intentional. The third and fifth agree on the probe at I
    # only after their ordinary beta steps. Check counts independently.
    wrappers = [Z, app(lam(Z), P), app(P, Z), app(P, app(P, Z)),
                app(lam(app(0, Z)), P), app(app(P, I), Z),
                app(app(P, lam(0)), app(P, Z)), app(app(P, P), Z)]
    weights = []
    for u in wrappers:
        result = query(u, I)
        assert result is not None and result[0] == Z
        weights.append(result[1])
    assert weights == [0, 0, 1, 2, 1, 1, 2, 2]
    hits = Counter()
    seen = 0
    for size in range(4):
        for seq in product(range(len(wrappers)), repeat=size):
            y = I
            for i in reversed(seq):
                y = substitute_free(wrappers[i], Z, y)
            k = sum(weights[i] for i in seq)
            assert query(y, I) == ("binder", k)
            a = substitute_free(y, P, omega)
            # Only compare actual common reducts. No negative beta test.
            for _ in range(7):
                a = development(a)
            hits[(a, k)] += 1
            seen += 1
    assert len({a for a, k in hits}) == len(hits)
    print("Words through length 3", seen, "witnessed pairs",
          sum(n*(n-1)//2 for n in hits.values()))

    # Omitting the head condition on the final input would be false.
    # Half half reduces to omega (half half), so a weight-1 word and
    # the empty word agree there. The extra argument has no head binder.
    half = lam(app(omega, app(0, 0)))
    x = app(half, half)
    assert substitute(half[0], half) == app(omega, x)
    # A semantic identity on I alone does not entail open identity.
    assert query(I, I) == ("binder", 0) and query(I, I)[0] != Z


def overlays():
    # Give different subsets of the same literal omega sites the value
    # supplied through P. Every convergent reading must give the same count.
    # The common text can itself contain additional, unmarked omega sites.
    templates = [
        ((0, 1), 2), (0, (1, 2)), ((0, (1, 2)), (3, I)),
        (I, ((0, 1), ((2, 3), (4, I)))),
        ((0, ((1, 2), 3)), ((4, I), I)),
    ]
    # Integer sites are not variables here. Every actual lambda is the
    # closed constant I, which is left intact.
    def fill(template, subset):
        if isinstance(template, int):
            return P if template in subset else omega
        if is_binder(template):
            return template
        return tuple(fill(t, subset) for t in template)

    observed = inconclusive = compared = 0
    for t, value in product(templates, (I, K, lam(I), lam(lam(I)), lam(lam(0)))):
        answers = []
        for bits in product((0, 1), repeat=5):
            subset = {i for i, bit in enumerate(bits) if bit}
            term = fill(t, subset)
            assert substitute_free(term, P, omega) == fill(t, set())
            result = query(term, value)
            if result is None:
                inconclusive += 1
                continue
            assert result[0] == "binder"
            observed += 1
            answers.append(result[1])
        for i, j in combinations(answers, 2):
            assert i == j
            compared += 1
    assert compared
    print("Head hits", observed, "compared pairs", compared, "UNKNOWN", inconclusive)


if __name__ == "__main__":
    triangles()
    words()
    overlays()
