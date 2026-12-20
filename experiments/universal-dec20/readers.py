"""Local checks for the auxiliary reduction systems in universal-dec20.md.
Use de Bruijn terms from replay.py. Negative integers are free variables.
All calls here are bounded. Failure to find a reduction is UNKNOWN.
"""
from itertools import product
from functools import lru_cache
from replay import lam, app, nodes, at, graft, step, substitute, cuts, replace

X, Y = -1, -2
I = lam(0)
K = lam(lam(1))
delta = lam(app(0, 0))
omega = app(delta, delta)


def half(arg):
    return lam(lam(app(app(1, 1), arg)))


def is_half(t):
    return (is_lam(t) and is_lam(t[0]) and is_app(t[0][0])
            and t[0][0][0] == app(1, 1))


def is_lam(t):
    return isinstance(t, tuple) and len(t) == 1


def is_app(t):
    return isinstance(t, tuple) and len(t) == 2


def data(t):
    return t[0][0][1]


D = half(0)
E = app(D, D)


def head(t):
    while is_app(t):
        t = t[0]
    return t


def core(t, mode):
    if mode == "body":
        return is_app(t) and is_half(t[0]) and is_half(t[1])
    return t == E


def replacement(t, mode):
    if t == omega:
        return K
    if mode == "body":
        # The two binders of the right half are retained. Rebase any
        # exterior indices at the additional binder, by beta substitution.
        from replay import shift
        return lam(shift(lam(lam(data(t[1]))), 1))
    return I if mode == "state" else lam(app(0, 0))


def rewrite(t, mode):
    """Ordinary one-step relation, without auxiliary parallel shortcuts."""
    for p in nodes(t):
        u = at(t, p)
        if is_app(u) and is_lam(u[0]):
            yield step(t, p)
        if u == omega or core(u, mode):
            yield graft(t, p, replacement(u, mode))


@lru_cache(maxsize=512)
def parallel(t, mode):
    if isinstance(t, int):
        return frozenset([t])
    if is_lam(t):
        return frozenset(map(lam, parallel(t[0], mode)))
    f, a = t
    ans = set()
    for g, b in product(parallel(f, mode), parallel(a, mode)):
        ans.add(app(g, b))
        if is_lam(f):
            ans.add(substitute(g[0], b))
        if t == omega or core(t, mode):
            ans.add(replacement(app(g, b), mode))
    if core(f, mode):
        for right, b in product(parallel(f[1], mode), parallel(a, mode)):
            action = replacement(app(f[0], right), mode)
            ans.add(substitute(action[0], b))
    return frozenset(ans)


def target(t, mode):
    if isinstance(t, int):
        return t
    if is_lam(t):
        return lam(target(t[0], mode))
    f, a = t
    if t == omega:
        return K
    if core(t, mode):
        return replacement(app(f, target(a, mode)), mode)
    arg = target(a, mode)
    if core(f, mode):
        act = replacement(app(f[0], target(f[1], mode)), mode)
        return substitute(act[0], arg)
    if is_lam(f):
        return substitute(target(f[0], mode), arg)
    return app(target(f, mode), arg)


def bodies():
    # Includes potential capture, a redex which copies, one which
    # erases, and a nested rule of each kind.
    yield from (0, 1, 2, X, Y, I, omega, E, app(1, 0), app(0, 1),
                app(I, 0), app(delta, 1), app(lam(2), 0))


def triangles():
    count = choices = 0
    for mode in ("state", "double", "body"):
        tests = [E, omega, app(E, I), app(omega, K), app(E, E),
                 app(omega, E), app(E, omega), app(I, E), app(delta, omega)]
        # Keep one large payload at a time. Enumerating the full product
        # at two nested contractions can duplicate either test body.
        small = list(bodies())[:6]
        both = list(product(small, repeat=2))
        for z in list(bodies())[6:]:
            both.extend(((z, 1), (0, z)))
        for x, y in both:
            r = app(half(x), half(y))
            tests.extend((r, app(r, X), lam(r), app(lam(r), I)))
        tests.append(app(half(app(half(0), half(1))), half(0)))
        for t in tests:
            parallel.cache_clear()
            goal = target(t, mode)
            moves = parallel(t, mode)
            assert all(r in moves for r in rewrite(t, mode))
            count += 1
            for u in moves:
                choices += 1
                assert goal in parallel(u, mode), (mode, t, u, goal)
    print("Parallel triangles", count, "branches", choices)


def blocked(t, depth=100):
    """Recognize the grammar of the state test, without beta search."""
    def p(u, level):
        if level <= 0:
            return False
        if is_lam(u) and is_app(u[0]):
            return p(u[0][0], level-1)
        return (is_app(u) and all(is_half(r) and blocked(data(r), level-1)
                                  for r in u))

    while is_app(t):
        if p(t[0], depth):
            return True
        t = t[0]
    return t == X


def mask(t, target_term, mode):
    if head(t) == X or (mode != "body" and blocked(t)):
        return True
    if isinstance(t, int) or isinstance(target_term, int):
        return t == target_term
    return len(t) == len(target_term) and all(mask(u, v, mode)
        for u, v in zip(t, target_term))


def reaches_mask(t, sought, mode, budget):
    if mask(t, sought, mode):
        return True
    seen = {t}
    front = [t]
    for _ in range(budget):
        nxt = []
        for u in front:
            for v in rewrite(u, mode):
                if mask(v, sought, mode):
                    return True
                if v not in seen:
                    nxt.append(v)
                    seen.add(v)
        front = nxt
        if not front:
            break
    return False


def mask_tests():
    counts = {}
    for mode in ("state", "double", "body"):
        n = 0
        cases = [omega, E]
        if mode == "body":
            cases += [app(half(app(0, 1)), half(2)),
                      app(half(Y), half(app(I, 0))),
                      app(half(E), half(Y))]
        for t in cases:
            w = replacement(t, mode)
            # Every antichain of initial positions, including the root.
            for keep in cuts(t, False):
                u = replace(t, keep)
                assert reaches_mask(u, w, mode, 8), (t, u, mode)
                n += 1
        counts[mode] = n
    print("Lifted cut masks", counts)


def controls():
    a, b = app(E, I), app(E, K)
    assert I in parallel(a, "state") and K in parallel(b, "state")
    assert I != K
    assert target(a, "body") == target(b, "body") == lam(lam(0))

    # The second slot is used by the body reader. The first is consumed.
    c, d = app(half(0), half(1)), app(half(1), half(0))
    assert target(app(c, I), "body") == K
    assert target(app(d, I), "body") == lam(lam(0))
    # A changed right half can permanently block the literal state rule
    # without exhibiting a bare X head in ordinary weak head reduction.
    active = half(app(X, 0))
    z = app(app(active, active), I)
    assert blocked(z) and head(z) != X
    for _ in range(6):
        z = next(t for t in rewrite(z, "state") if t != z)
        assert blocked(z)
    assert not mask(z, I, "body")
    # E at the state reader with a non-binder result would have a peak
    # between that result and a lambda. The actual rule always uses lambda.
    unfolded = step(E, ())
    assert unfolded == lam(app(E, 0)) and not is_lam(omega)
    print("Positive, crossed and blocked examples passed")


if __name__ == "__main__":
    triangles()
    mask_tests()
    controls()
