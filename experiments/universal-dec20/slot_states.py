"""Finite checks of §§64–67. Run with Python 3.12.

All beta steps here are also checked by named substitution. Apart from the
stack test, O and J are free heads. No count follows from these examples.
"""
from collections import Counter
from itertools import product

from cuts import redexes
from field_cycle import bind
from replay import at, nodes
from words import development
from zero_power import I, K, O as omega, app, beta, fill, normal, stats

A, B, C, Z, X, Y, W, V, P, Q, R, F, O, J, T = range(-1, -16, -1)
cnt = Counter()


def abs_on(xs, body):
    for x in reversed(xs):
        body = bind(x, body)
    return body


def drops(m, z):
    return all(at(m, pos) != z for pos in nodes(m))


def guard(m):
    if isinstance(m, int):
        return m
    if len(m) == 1:
        return (guard(m[0]),)
    f, r = m
    if isinstance(f, tuple) and len(f) == 1:
        return app(Q, guard(f), guard(r))
    return app(guard(f), guard(r))


def full(m):
    res = m
    for pos in sorted(redexes(m), key=len, reverse=True):
        res = beta(res, pos)
    assert res == development(m)
    cnt["rounds"] += 1
    return res


def stack():
    left, right = [bind(X, app(O, app(X, b))) for b in (K, I)]
    # Supplying z directly to either operator misses the difference.
    for f in (left, right):
        assert not drops(normal(app(f, Z)), Z)
    for b in (I, K, omega, app(omega, K)):
        for depth in range(1, 6):
            a = bind(X, app(X, b, Z))
            for _ in range(depth):
                a = app(I, a)
            # Freezing all redexes from the start can destroy the hit.
            assert not drops(normal(app(left, guard(a))), Z)
            for _ in range(depth+1):
                a = full(a)
            u = guard(a)
            assert not list(redexes(u))
            assert sum(at(u, p) == Z for p in nodes(u)) == 1
            assert drops(normal(app(left, u)), Z)
            assert not drops(normal(app(right, u)), Z)
            v = fill(u, Q, omega)
            assert all(at(v, pos) == omega for pos in redexes(v))
            cnt["normal_stacks"] += 1


def state(p, *xs):
    return bind(T, app(p, app(T, *xs)))


def display(a, b, c):
    return abs_on([X, Y], app(a, app(X, app(b, bind(W, app(c, app(Y, W)))))))


def assemble(p, z):
    return display(*[app(coef, state(p, *xs)) for coef, xs in zip(
        z, [(X, Y), (X, Y), (X, Y, W)], strict=True)])


def update(f):
    # Three slots, two hidden. A discarded argument stores a recursive
    # call, and the third slot receives a state under an extra binder.
    u = app(f, app(K, I), app(f, X, Y))
    v = app(f, I, I)
    w = app(f, app(K, I), bind(V, app(O, X, W, app(f, V, Y))))
    return display(app(O, u), app(O, v), app(O, w))


def base(a, b, c):
    r = app(O, app(a, I))
    return r, app(O, app(a, app(b, bind(W, app(c, W))))), r


def lift(p, z, wrong=False):
    a, b, c = z
    f = assemble(p, z)

    def reg(*terms, width=2):
        xs = [X, Y, W][:width]
        return bind(T, app(R, abs_on(xs, app(T, *terms))))

    h = reg(app(K, I), app(f, X, Y))
    i = reg(I, I)
    j = reg(I, I, W)
    arg = bind(V, app(O, X, I if wrong else W, app(f, V, Y)))
    k = reg(app(K, I), arg, width=3)
    inner = app(b, i, bind(W, app(c, j, W)))
    return (bind(R, app(O, app(a, h, I))),
            bind(R, app(O, app(a, i, inner))),
            bind(R, app(O, app(a, k, I))))


def rows():
    vals = (A, B, C)
    assert normal(update(display(*vals))) == normal(display(*base(*vals)))
    # Test open identity, projections, duplication, erasure, extra state.
    for p in (P, I, app(K, I)):
        for z in (vals, (I, I, I), (K, B, C), (A, K, C),
                  (bind(V, app(V, K)), B, C), (A, B, bind(V, app(V, I)))):
            l = normal(update(assemble(p, z)), 2000)
            r = normal(assemble(p, lift(p, z)), 2000)
            assert l == r
            cnt["lift"] += 1
            # Replacing the W in a saved field by I can break equality.
            if l != normal(assemble(p, lift(p, z, wrong=True)), 2000):
                cnt["wrong_state_detected"] += 1
    assert cnt["wrong_state_detected"]
    # A visible hole filled independently of the two nested slots.
    for h in (X, Y, app(X, Y), app(Y, T, X)):
        take = bind(R, app(R, abs_on([X, Y, V], h)))
        assert normal(assemble(I, (take, B, C))) == abs_on([X, Y], h)
        cnt["arbitrary_bodies"] += 1


def subsets():
    # Full finite data for (214) through three rows, with every initial
    # subset having a decreasing first step. Sharp path loses one per step.
    for s in range(1, 4):
        allsets = range(2**s)
        longest = 0
        for rows in product(allsets, repeat=s):
            nxt = [sum((1 << i) for i, r in enumerate(rows) if src & r)
                   for src in allsets]
            for start in allsets:
                if nxt[start] & ~start:
                    continue
                path = [start]
                while nxt[path[-1]] != path[-1]:
                    src = path[-1]
                    dst = nxt[src]
                    assert not (dst & ~src) and len(path) <= s
                    path.append(dst)
                longest = max(longest, len(path)-1)
                for mask in allsets:
                    active = [bool(mask & src) for src in path]
                    assert active == sorted(active, reverse=True)
                    cnt["observers"] += 1
                cnt["decreasing"] += 1
        assert longest == s


def examples():
    t = lambda x: bind(W, app(W, K, x))
    n = lambda a: abs_on([X, Y], app(a, app(Y, K)))
    d = lambda a: app(O, app(J, app(a, K)))
    nxt = lambda r: app(O, app(J, r), K)
    plus = lambda f: abs_on([X, Y], app(O, app(J, app(f, I, t(X))), app(Y, K)))
    move = lambda q, f: abs_on([X, Y], app(O, app(J, app(f, app(q, X), I)), app(Y, K)))
    pull = lambda q, f: bind(X, app(f, app(q, X)))
    assert normal(plus(n(A))) == normal(n(d(A)))
    for q in (Q, I, app(K, I), K):
        assert normal(move(q, n(A))) == normal(n(d(A)))
        assert normal(move(I, pull(q, F))) == normal(pull(q, move(I, F)))
        cnt["changes"] += 1
    assert normal(plus(plus(F))) == normal(n(app(O, app(J, nxt(app(F, I, t(I)))))))
    # The simpler example in §67.4 tests the stated directed return.
    alt = lambda f: abs_on([X, Y], app(f, X, bind(W, app(W, app(Y, K), X))))
    assert normal(alt(n(A))) == n(A)
    assert normal(alt(K)) == K
    assert normal(app(n(A), Z, I)) == app(A, K)
    assert normal(app(K, Z, I)) == Z
    # Retention at every checked depth, with a free input and a witness K.
    for init in (K, F):
        f, l = init, app(init, Z, I)
        for _ in range(7):
            out = normal(app(f, Z, I))
            assert out == normal(l) and not drops(out, Z)
            f, l = move(I, f), nxt(l)
            cnt["free_hits"] += 1


if __name__ == "__main__":
    stack()
    rows()
    subsets()
    examples()
    print(dict(sorted(cnt.items())), "audited", stats["beta"])
