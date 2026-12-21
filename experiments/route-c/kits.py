"""Finite controls for Route C. No conclusion about unrestricted equality."""
from algebra import call, head
from beta import app, cone, lam, parse, size, steps, subst
from wheels import I, K, encode


def opening(t, limit=200):
    for _ in range(limit):
        if lam(t):
            return t
        t = head(t, 1)
    raise AssertionError("no binder in fixture")


def choices():
    # Literal caller after plugging in the argument Z. Its reduction
    # under unused binders gives the delayed half of the previous test.
    z = parse("λh p a.p (λv.v) (λx y.x) (λv.v) (h p) a")
    for g in range(13):
        args = " ".join(["(λx.x)"] * g)
        params = " ".join(f"u{j}" for j in range(g))
        abstract = parse(f"λz {params} r.z (r {args} r)")
        half = head((abstract, z), 1)
        n = head(half, 1, (0,) * (g+1))
        assert not list(steps(n))
        for r in (half, n):
            prefix = call(r, *([I] * g), r)
            for p in (K, parse("λi j k.j i k")):
                assert opening((prefix, p)) == (call(p, I, K, I, (prefix, p), 0),)
        raw = call(half, *([I] * g), half)
        assert opening((raw, K)) == opening(call(z, raw, K))
    print("13 delay lengths, before and after contracting under binders")


def dispatch():
    # One branch with a normal self argument. F = λx a.a x E.
    # D is an atom when guarding the two applications of E = D D I.
    z = "(λh p a.p (λv.v) (λx y.x) (λv.v) (h p) a)"
    guard = "(λx a.i (i a x) (i (i r r) (λv.v)))"
    p = f"(λi j k.j {guard} t)"
    d = parse(f"λr b t.b (λu.u {z} {p}) (λv.v v)")
    assert not list(steps(d))
    e = call(d, d, I)
    for t in (I, K):
        out = head((e, t), 5)
        tag = out[1]
        assert not list(steps(tag))
        code = head(call(tag, I, K, I), 5)
        expect = ((((0, 1), e),),)
        assert expect in cone(code, limit=64, nodes=5000).parents
        # A guard around every application *inside* D would be different.
        assert encode(expect, 2) != tag[0][0][0][0][1]
    print("normal dispatcher and literal restoration for two tags")


def guards():
    # Guarded field after the delayed last argument has been consumed.
    # Test every descendant of the masked terms, including duplication
    # and discard. Every one reaches a no-larger unmasked descendant.
    count = 0
    for b in ("a ((λx.x x) (λu.u))", "(λx.a) ((λz.z) a)",
              "a (λx.(λy.x y) a)", "(λx.x a) (λz.a z)"):
        plain = parse("λa." + b)
        marked = subst(encode(plain), I)
        old, new = cone(plain), cone(marked, limit=1500)
        assert old.complete and new.complete
        for w in new.parents:
            reachable = cone(w, limit=1500)
            assert reachable.complete
            assert any(r in old.parents and size(r) <= size(w) for r in reachable.parents)
            count += 1
    # Replacing a guard by an arbitrary term convertible to I need
    # not give a size-nonincreasing step through its pending computation.
    t = parse("(λx.x x x x x x) (λu.u)")
    assert opening(t) == I and size(head(t, 1)) > size(t)
    print(count, "guard descendants, plus an expanding first step")


def late():
    # Work *under* the lambda, with the final rigid argument still pending.
    # The possible earlier right endpoints all retain it. Negative control
    # removes this final operand so the test no longer applies.
    a = parse("λr n f k.n (k f) (λm.r r m (λv.f) k)")
    c = parse("λr n f k.n (k f) (λm.r r m (f (λv.v)) k)")
    assert not list(steps(a)) and not list(steps(c))
    numeral = K
    for n in range(1, 13):
        numeral = (((0, numeral),),)
        half = I
        for _ in range(n):
            half = (half,)
        delay = call(half, *([I] * n))
        # Pass the first accumulated term to the second loop. Neither
        # loop descends into the delayed syntax on the head path.
        cont = head(call(parse("λc n f.c c n f (λl u.l)"), c, numeral), 2)
        raw = call(a, a, numeral, I, cont)
        assert opening(raw) == (delay,)
        t = call(delay, parse("λx a.a x (λv.v)"), K, 0)
        for _ in range(n+3):
            assert app(t) and t[1] == 0
            s = t
            t = head((t,), 1, (0,))[0]
        assert t == ((0, K), I)
        assert s[1] == 0 and s[0][0][1] == I
        assert delay != I and call(delay, K)[1] != 0
    print("12 waits under the receiver, plus missing-receiver controls")


if __name__ == "__main__":
    choices()
    dispatch()
    guards()
    late()
