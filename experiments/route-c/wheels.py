"""Check the head paths and negative controls. Does not test unbounded separation."""
from algebra import call, head, parse
from beta import app, lam, steps, subst

I = parse("λx.x")
K = parse("λx y.x")
bad = parse("λi j k x a.a")
F = parse("λx a.a ((λu.u) x)")
V = parse("λr t a.a ((λu.u) (r r t))")
W = (V, V)


def field(x):
    return subst(F[0], x)


def rotations():
    # The fixture H puts x at (0,1,1) under each binder.
    slot = (0, 1, 1)
    for n in range(1, 13):
        args = [f"v{i}" for i in range(n)]
        spine = " ".join(args + args[:1])
        half = parse(f"λ{' '.join(args)} a.a ((λu.u) ({spine}))")
        prefix = call(half, *([half]*(n-1)))
        wheel = (prefix, half)
        assert head(wheel, n) == field(wheel)
        for z in (I, K, bad):
            term = (prefix, z)
            for i in range(n):
                term = head(term, n, slot*i)
            expected = call(z, *([half]*(n-1)), z)
            for _ in range(n):
                expected = field(expected)
            assert term == expected
            assert head((W, z), 2) == field((W, z))
    print("12 wheel openings and 36 rotations checked")


def encode(t, depth=0):
    if lam(t):
        return (encode(t[0], depth+1),)
    if app(t):
        return ((depth, encode(t[0], depth)), encode(t[1], depth))
    assert t < depth
    return t


def delayed():
    unguarded = encode(F)
    # Three binders i,j,k. Shift i by placing two more abstractions
    # inside F's guard via the parser for this concrete fixture.
    assert (unguarded,) == parse("λi x a.i a (i (λu.u) x)")
    tags = ["(λu.u)", "(λu.u u)", "((λu.u u) (λu.u u))"]
    codes = [parse(f"λi j k.j (λx a.i a (i (λu.u) x)) {q}") for q in tags]
    assert len(set(codes)) == len(codes)
    for g in range(1, 9):
        copies = " ".join("i0" for _ in range(g))
        body = f"λr p a.p i0 k i0 (r {copies} r p) a"
        u = head(parse(f"(λi0 k.{body}) (λx.x) (λx y.x)"), 2)
        assert not list(steps(u))
        n = u
        for _ in range(g):
            n = (n,)
        prefix = call(n, *([I]*g), n)
        assert head((prefix, bad), g+2) != I
        assert head(head((prefix, bad), g+2), 5, (0,)) == I
        assert head((W, bad), 2) != I
        for p in codes:
            x = (prefix, p)
            r = x
            for _ in range(g):
                # Before all guards are paid, redexes outside the
                # trailing p consist of just the head contraction.
                assert len([a for a, _ in steps(r) if a[:1] != (1,)]) == 1
                r = head(r, 1)
                assert r[1] == p
            assert r == ((u, n), p)
            opened = head(r, 2)
            assert opened == ((call(p, I, K, I, x, 0),))
            # Decode under the binder without touching the old argument.
            after = head(opened, 5, (0,))
            after = head(after, 1, (0, 0, 0, 0, 0))
            after = head(after, 1, (0, 0, 0, 0, 0, 1))
            assert head(after, 2, (0,)) == field(x)
    print("24 delayed openings including a divergent tag, 8 bad arguments")


if __name__ == "__main__":
    rotations()
    delayed()
