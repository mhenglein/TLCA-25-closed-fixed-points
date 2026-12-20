"""Finite controls for §§68–71. Python 3.12, one worker.

The guards and recursive stream are ordinary terms. In the action check
J and Ω are free heads, A is a fixed letter on the retract, and H is a
free constant. No kernel or closed-only equality is decided here.
"""
from collections import Counter

from cuts import redexes
from field_cycle import bind, pack
from slot_states import abs_on, drops, guard, Q
from zero_power import I, K, O as omega, app, beta, fill, normal, stats

A, B, C, Z, X, Y, S, V, P, _, R, F, O, J, T, H, L = range(-1, -18, -1)
zero = bind(X, I)
obs = abs_on([B, C], app(B, Z))
start = bind(X, app(X, obs))
cnt = Counter()


def stream(x):
    return abs_on([B, C], app(C, x))


def delta(x):
    return bind(R, app(x, stream(R)))


def move(s):
    return bind(C, app(s, delta(C)))


def eta(t):
    return bind(C, app(t, C))


def post(p, s):
    return bind(C, app(p, app(s, C)))


def adjust(p, f):
    return bind(S, app(f, post(p, S)))


def row(p, f, mark=A, skip_eta=False):
    r = app(p, app(S, H))
    y = app(f, S if skip_eta else eta(S))
    return bind(S, app(O, app(J, pack(r, mark, y, app(f, move(S))))))


def guard_test():
    # All descendants in ten finite reduction graphs. A new
    # redex can involve a binder supplied by the original template.
    for v in (app(X, zero), app(X, zero, K)):
        for u in (abs_on([X, Y], app(Y, X)),
                  abs_on([X, Y], app(Y, app(I, X), app(I, X))),
                  abs_on([X, Y], app(Y, bind(B, X))),
                  abs_on([X, Y], app(X, app(Y, X))),
                  omega):
            template = bind(X, app(A, v, bind(B, app(B, v))))
            assert not list(redexes(template))
            assert drops(normal(app(template, obs)), Z)
            seen, stack = set(), [fill(template, A, u)]
            while stack:
                r = stack.pop()
                if r in seen:
                    continue
                seen.add(r)
                assert len(seen) <= 200
                x = guard(r)
                assert not list(redexes(x))
                assert drops(normal(app(x, obs)), Z)
                cnt["guarded"] += 1
                for a in redexes(r):
                    stack.append(beta(r, a))
                    cnt["arrows"] += 1
    # Arbitrary nonnormal templates do not have the same guarantee.
    bad = bind(X, app(zero, X))
    assert drops(normal(app(bad, Z)), Z)
    assert not drops(normal(app(guard(bad), Z)), Z)


def shifting():
    half = abs_on([X, R], app(R, zero, app(X, X)))
    h0 = app(half, half)
    # One open check of delta H = H, stopping before the next H.
    h1 = beta(h0, ())
    t = beta(delta(h0), (0, 0))
    for pos in ((0,), (0, 0), (0,), (0, 0), (0,)):
        t = beta(t, pos)
    assert t == h1
    chain, u, a = [h0], start, obs
    for n in range(13):
        assert u == bind(X, app(X, a))
        assert normal(app(u, h0)) == I
        for k, h in enumerate(chain):
            y = normal(app(u, guard(h)))
            b = obs
            for _ in range(n-k):
                b = stream(b)
            assert y == app(Q, half, half, b)
            assert not drops(y, Z)
            cnt["retained"] += 1
        more = chain[-1]
        for _ in range(13-n):
            more = bind(R, app(R, zero, more))
            assert normal(app(u, guard(more))) == I
            cnt["lost"] += 1
        a = stream(a)
        u = normal(move(u))
        chain.append(bind(R, app(R, zero, chain[-1])))
    assert guard(chain[0]) == app(Q, half, half)
    # Opposite direction in delta: applying it to a finite
    # approximation would add a good layer at every step.
    t = guard(h0)
    for _ in range(5):
        t = bind(R, app(R, zero, t))
        assert normal(app(start, t)) == I


def action():
    for p in (P, I, K, zero, bind(X, pack(X, X))):
        assert normal(post(p, move(S))) == normal(move(post(p, S)))
        assert normal(eta(post(p, S))) == normal(post(p, eta(S)))
        assert normal(app(post(p, S), H)) == normal(app(p, app(S, H)))
        x = normal(adjust(I, F))
        assert normal(adjust(I, x)) == x
        y = normal(adjust(p, x))
        for _ in range(3):
            x = normal(row(I, x))
            y = normal(row(p, y))
            assert normal(adjust(p, x)) == y
            cnt["actions"] += 1
        # The protection on A is necessary for this comparison.
        lhs = normal(adjust(p, row(I, F, mark=F)))
        rhs = normal(row(p, adjust(p, F), mark=adjust(p, F)))
        cnt["bad_A"] += lhs != rhs
    assert normal(adjust(zero, F)) == bind(S, app(F, zero))
    e = bind(X, eta(X))
    assert I != e and normal(adjust(I, I)) == e
    assert normal(row(I, I)) == normal(row(I, e))
    assert normal(row(I, I, mark=I)) != normal(row(I, e, mark=e))
    assert normal(adjust(I, row(I, F, skip_eta=True))) != normal(row(I, F, skip_eta=True))
    assert cnt["bad_A"] > 0


if __name__ == "__main__":
    guard_test()
    shifting()
    action()
    print(dict(sorted(cnt.items())), "audited", stats["beta"])
