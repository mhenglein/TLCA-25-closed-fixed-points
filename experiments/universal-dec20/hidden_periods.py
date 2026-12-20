"""Finite tests for the two orders of composition in §§52–54.

A spare rigid name in a literal binder replaces the list body. The reductions
test the two steps at H and the factorization at the binder. They do not
test list separation. The small guarded printer makes finitely many branch
choices with the designated address, tag and identity arities.
"""
from itertools import product

from field_cycle import bind, pack
from zero_power import I, K, app, beta, lam, normal, spine, stats

D, Y, P, U, F, A, X, V, N, W = range(-19, -9)
other = lam(2, 0)
flip = lam(1, app(0, other, K))


def J(t):
    return bind(W, app(U, W, t))


def advance(t):
    op, args = spine(t)
    assert isinstance(op, tuple) and args and len(op) == 1
    return beta(t, (0,)*(len(args)-1))


def weak(t, cap=180):
    for _ in range(cap):
        op, args = spine(t)
        if isinstance(op, int) or not args:
            return t
        t = advance(t)
    raise RuntimeError('UNKNOWN: weak head cap')


def iterate(g, n, t):
    for _ in range(n):
        t = g(t)
    return t


def two_orders(r):
    body = iterate(lambda t: J(app(D, D, t)), r, Y)
    half = bind(D, bind(Y, app(D, D, body)))
    H = app(half, half)

    def S(t):
        return J(app(H, t))

    def R(t):
        return app(H, J(t))

    def unroll(t):
        start = app(H, t)
        middle = advance(start)
        assert middle[1] == t
        assert advance(middle) == app(H, iterate(S, r, t))
        assert app(H, iterate(S, r, t)) == iterate(R, r, start)
        stats["unrolls"] += 1

    # Replacing insertion by the application of an abstraction introduces
    # an extra redex. Force both presentations through the first binder.
    op = bind(X, S(X))
    choose = bind(F, app(bind(X, app(F, app(X, X))),
                         bind(X, app(F, app(X, X)))))
    chosen = app(choose, op)
    exposed = weak(chosen)
    inner = bind(X, app(op, app(X, X)))
    assert exposed == J(app(H, app(inner, inner)))
    assert weak(app(inner, inner)) == exposed
    assert chosen != exposed and app(op, Y) != S(Y)
    stats["binder_stops"] += 2
    for t in (Y, J(Y), chosen):
        unroll(t)
        for i, n in product(range(r+1), range(3)):
            x = app(H, iterate(S, i, t))
            y = iterate(advance, 2*n, x)
            assert y == app(H, iterate(S, i+n*r, t))
            if i+n*r:
                assert y[1] == J(app(H, iterate(S, i+n*r-1, t)))
                assert (i+n*r-1) % r == (i-1) % r
            else:
                assert y[1] == t
            stats["stops"] += 1
    # If the operator were R instead of S this stopping argument would
    # fail. In the displayed presentation R applied to Y is an application
    # after every whole number of head blocks.
    for k in range(1, 5):
        assert len(iterate(advance, 2*k, R(Y))) == 2
        stats["wrong_order"] += 1


def printer():
    zero = other
    succ = lam(3, app(1, app(2, 1, 0)))
    double = bind(A, app(succ, app(succ, A)))
    # E has the printer head shape with a finite selector in Build.
    # The three rigid payloads stand in for the actual exposed sources.
    for selector in (K, other):
        p = pack(I, X)
        q = pack(bind(A, app(A, I)), V)
        build = app(N, flip, K, app(selector, p, q), q)
        guarded = app(build, other)
        half = bind(D, bind(N, app(N, I, I, I, guarded)))
        for level in range(5):
            base = iterate(lambda t: app(double, t), level, zero)
            for odd, address in enumerate((base, app(succ, base))):
                t = app(half, half, address)
                expected = X if not odd and selector == K else V
                # Check the first representative of each operator arity,
                # then use the identical reduct on the rest of that run.
                previous = None
                arities = []
                for _ in range(200):
                    if t in (X, V):
                        break
                    f, arg = t
                    if arg != previous:
                        h, args = spine(weak(app(f, P)))
                        assert h == P and len(args) in (0, 2, 4)
                        arities.append(len(args))
                        if len(args) == 2:
                            assert normal(args[0]) == (I if expected == X
                                                       else bind(A, app(A, I)))
                        previous = arg
                    t = advance(t)
                    stats["guard_steps"] += 1
                else:
                    raise RuntimeError("UNKNOWN: printer cap")
                assert t == expected and arities == [4, 0, 2, 0]
                stats["addresses"] += 1


def mixed(r):
    # One default u, a second fixed value v and a cycle of size r.
    # x+q is a distinct raw input projecting to the same S value as x.
    q, u, v = r+2, 0, 1
    s = [0, 1, *range(3, q), 2]
    for raw in range(2*q):
        t = raw % q
        for w in range(q):
            # w = N(t,w). At t different from u and w different from u
            # the only bound on the output used here is exact period r.
            if t == u:
                if w != s[w]:
                    continue
            elif w < 2:
                continue
            if t == u and w != u:
                # A fixed point of S does not have to be its choice.
                stats["choice_needed"] += 1
                continue

            def possible(x, y):
                if x == u:
                    return [s[y]]
                if y == u:
                    return [s[x]]
                return range(2, q)

            for a, b, c in product(possible(t, v), possible(v, w), possible(t, t)):
                if t == u:
                    assert (a, b, c) == (v, v, u)
                    stats["default"] += 1
                else:
                    for x in a, b, c:
                        cycle = [iterate(s.__getitem__, j, x) for j in range(r)]
                        assert len(set(cycle)) == r and s[cycle[-1]] == x
                    stats["proper"] += 1
                stats["off_image"] += raw >= q


if __name__ == '__main__':
    printer()
    for period in range(2, 8):
        two_orders(period)
        mixed(period)
    print(dict(sorted(stats.items())))
