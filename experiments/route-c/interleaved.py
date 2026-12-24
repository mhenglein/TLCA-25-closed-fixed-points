"""Finite challenges for route-c-interleaved.md. J is a normal test wrapper."""
from itertools import product

import beta
import reference
from feedback_rows import apply, contract
from no_reset import seal
from trace_width import I, K, OMEGA

A = beta.parse("λh.h (λx y.x)")
b = (K,)
H, D, L = (beta.parse(f"λa u v.{name}") for name in "a u v".split())
J = beta.parse("λx r.r x")
TESTS = (beta.steps, reference.steps)


def up(t):
    return beta.lift(t, 1)


def pack(a, u, v):
    return (apply(0, up(a), up(u), up(v)),)


def shift(p):
    return ((0, (up(p), b)),)


def base(y):
    return pack((y, H), seal(I, (y, L)), (J, (y, D)))


def stage(p, y, c):
    z = pack((y, H), seal(I, c), (J, (y, D)))
    return p, (apply(0, up(z), seal(0, up(c))),)


def step(t):
    return (stage(0, (up(t), A), apply(up(t), shift(0), L)),)


def delayed(y):
    c = apply(0, b, base(up(y)), seal((0, b), (up(y), L)), L)
    return (stage(0, base(up(y)), c),)


def first(t):
    if not isinstance(t, tuple) or t == OMEGA:
        return None
    if beta.app(t) and beta.lam(t[0]):
        return ()
    for i, sub in enumerate(t):
        pos = first(sub)
        if pos is not None:
            return (i,) + pos
    return None


def reduce(t, engine=beta.steps):
    # All examples normalized here terminate after ignoring Omega's self-loop.
    for _ in range(500):
        pos = first(t)
        if pos is None:
            return t
        t = contract(engine, ((t,),), (0, 0) + pos)[0][0]
    raise AssertionError("finite test fuel")


def restricted(t, a):
    # lambda p. manufacture the sealed value without extracting its argument.
    # S x y = p b a (Omega (p b) (x L)).
    s = ((apply((2, b), beta.lift(a, 3), seal((2, b), (1, L))),),)
    # Lambda f.f (lambda x y i j.x D) S I
    choose = beta.parse("λx y i j.x (λa u v.u)")
    dispatch = (apply(0, choose, up(s), I),)
    triple = pack((up(a), H), (up(t), dispatch), (J, (up(a), D)))
    c = apply(up(t), shift(0), L)
    return ((0, (apply(0, up(triple), seal(0, up(c))),)),)


def identities():
    for engine in TESTS:
        nf = lambda t: reduce(t, engine)
        assert nf(shift(0)) != A
        assert nf(shift(shift(0))) == nf(shift(A)) == A
        assert nf((step(0), A)) == nf(base((0, A)))
        assert nf(step(step(0))) == nf(delayed((0, A)))
        assert nf((delayed(0), A)) == nf(base(base(0)))
        assert nf(step(delayed(0))) == nf(delayed(base(0)))
        t = delayed(0)
        assert nf((restricted(t, 1), A)) == nf(base(1))
        assert nf(restricted(t, (t, A))) == nf(step(t))
        assert nf((restricted(0, 1), A)) != nf(base(1))
        assert nf((restricted(step(0), 1), A)) != nf(base(1))
        # Specialize the parameterized occurrence and project the second slot.
        assert nf(apply(step(0), ((0, 2),), L)) == nf(
            apply(1, base((0, A)), seal(1, apply(0, A, L)), L))
        assert nf((pack(I, K, 0), L)) == 0
    print("both reducers agree on the shift, projection and two-step factorization")


def depths(t, depth=0, ancestors=()):
    if isinstance(t, int):
        return [ancestors] if t == depth else []
    xs = []
    for i, child in enumerate(t):
        path = ancestors
        if i and beta.app(t[0]) and t[0][0] == OMEGA:
            path += (t[0][1],)
        xs += depths(child, depth + beta.lam(t), path)
    return xs


def attempts():
    # w=0 and p=1. Try to make Omega (p b) v without its parent.
    choices = (I, K, L, 1, (I, 1), A, (b, 1), beta.parse("λf.f (λu v.v)"),
               beta.parse("λf.f (λu v.v) (λx.x)"), beta.parse("λf.f (λa b.a b)"))
    count = exposed = 0
    for n in range(2, 10):
        y = pack(I, 0, I) if n % 2 == 0 else pack(I, I, 0)
        for _ in range(n-2):
            y = reduce(base(y))
        t = reduce(delayed(y))
        a = reduce(base(base(y)))
        v = reduce((base(y), L))
        target = seal((1, b), v)
        m = (n-1)//2
        assert list(map(len, depths(v))) == [m]
        assert depths(a) and all(len(r) == m+1 and r[0] == I for r in depths(a))
        assert depths(t) and all(len(r) == m+1 for r in depths(t))
        assert depths(target)[0][0] == (1, b)
        # Negative control. A receiver can reveal a seal with a *different* header.
        raw = (t, beta.parse("λf.f (λu v.v)"))
        assert reduce(raw) == seal(beta.parse("λu v.v"), v)
        for s in choices:
            for candidate in ((t, s), (a, s), apply(t, s, L), (t, (s, b))):
                u = reduce(candidate)
                assert u != target
                assert all(len(r) >= m+1 for r in depths(u))
                exposed += u == seal(beta.parse("λu v.v"), v)
                count += 1
    assert exposed
    print(count, "attempts at eight depths,", exposed, "extractions with another header")


def finite_actions():
    # Check the abstract fixed-class correspondence forced by E P = G^2.
    count = 0
    for f in product(range(3), repeat=3):
        for hidden in product(range(2), repeat=6):
            def g(pair):
                a, r = pair
                return f[a], hidden[2*a+r]
            if any(g(g((x, 0))) != g(g((x, 1))) for x in range(3)):
                continue
            fixed = [x for x in range(3) if f[x] == x]
            lifted = [z for z in product(range(3), range(2)) if g(z) == z]
            assert [x for x, _ in lifted] == fixed
            assert lifted == [g(g((x, 0))) for x in fixed]
            count += 1
    print(count, "finite actions with the required two-step identity")


if __name__ == "__main__":
    identities()
    attempts()
    finite_actions()
