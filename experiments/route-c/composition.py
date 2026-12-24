"""Try to break input encoding at nested calls, binders and erased arguments."""
from beta import lam, parse, steps, subst
from clocks import check_round, dev
from phases import locations
import reference


def nf(t):
    for _ in range(96):
        edge = next(steps(t), None)
        if edge is None:
            return t
        p, t1 = edge
        assert dict(reference.steps(t))[p] == t1
        t = t1
    raise AssertionError("UNKNOWN: exceeded 96 leftmost steps")


def equation(args, context, calls):
    # context.format inserts each call at its original binders. At a kept
    # subterm inside an argument, the whole input function must be replaced.
    def fill(xs):
        return context.format(*["("+s+")" for s in xs])

    def encode(ctrl, state):
        return f"(λk.{ctrl} (k {state}))"

    def represent(ctrl, w):
        return f"(λ{args}.{w} {encode(ctrl, args)})"

    def update(ts):
        terms = " ".join("("+v.replace("@", represent("c", "w"))+")" for v in ts)
        return f"w (λk.a (λ{args}.k {terms}))"

    body = fill(["y "+" ".join("("+v.replace("@", "y")+")" for v in ts)
                 for ts in calls])
    op = f"(λy {args}.{body})"
    phi = "(λw a."+fill(map(update, calls))+")"
    lhs = parse("λc w."+op+" "+represent("c", "w"))
    rhs = parse("λc w."+represent("c", f"({phi} w)"))
    assert nf(lhs) == nf(rhs)
    # The constant control removes every original argument, including
    # occurrences beneath inner calls. Check this with w left free.
    drop = represent("(λp q.q)", "w")
    assert nf(parse("λw."+drop)) == parse(f"λw {args}.w (λk q.q)")
    # With the identity control any X can be recovered after application.
    read = f"(λa.a (λ{args}.f {args}))"
    assert nf(parse("λf."+represent("(λt.t)", read))) == parse(f"λf {args}.f {args}")


def test_equations():
    cases = [
        ("x", "{0}", [("x",)]),
        ("x", "λs.s {0} {1}", [("x",), ("s x",)]),
        ("x", "λs.s {0}", [("s (@ (x s))",)]),
        ("x", "(λp.p p) {0}", [("x (@ x)",)]),
        ("x", "(λp.{0}) {1}", [("p (@ (p x))",), ("x x",)]),
        ("x y0", "λs.s {0} {1}", [("s x", "y0"), ("@ y0 x", "s x y0")]),
        ("x y0", "λs t.s {0} (λp.p {1})",
         [("x y0", "t"), ("p (@ x p)", "s (@ t y0)")]),
        ("x y0 z", "λs.s {0} {1} {2}",
         [("s x", "z", "y0"), ("z", "x", "s"), ("z", "y0", "x")])]
    for args, context, calls in cases:
        equation(args, context, calls)
    # Outside the hypothesis, an unguarded use of x survives constant input.
    bad = parse("λu.(λy x.x (y x)) (λx.u)")
    assert nf(bad) == parse("λu x.x u")
    print(len(cases), "intertwining identities and controls, arities 1 to 3")


def test_projection():
    # Keep s, omit t. A hidden field can use t even in the kept field of
    # an inner call. A kept field can itself require recursive translation.
    op = "(λy s t b.b (y (y s t) (b t)) (y (b s) (y t s)))"
    assert nf(parse("λu."+op+" (λs t.u s)")) == parse("λu s t b.b (u (u s)) (u (b s))")

    def rep(w):
        return f"(λs t.{w} s (λk.c (k s t)))"
    inner = "(w s (λk.a (λs t.k s t)))"
    left = f"(w {inner} (λk.a (λs t.k ({rep('w')} s t) (b t))))"
    right = f"(w (b s) (λk.a (λs t.k (b s) ({rep('w')} t s))))"
    phi = f"(λw s a b.b {left} {right})"
    assert nf(parse("λc w."+op+" "+rep("w"))) == nf(parse("λc w."+rep(f"({phi} w)")))
    # Full tuple reconstruction, including both arguments, uses beta alone.
    assert nf(parse("λf.(λc."+rep("(λs a.a f)")+") (λx.x)")) == parse("λf s t.f s t")
    print("partial projection and nested kept arguments checked")


def test_approximation():
    # The free variable 0 in a body is the hole, y is a separate binder.
    count = 0
    for op in ("λx.x", "λx.x x", "λx z.z x", "λx y.y", "λx y.x y",
               "λx.(λy.y) (λz.x z)"):
        f = parse(op)
        for obs in ("λx.x", "λx y.x y", "λx y.y x x", "λx y.y"):
            body = parse(obs)[0]
            m = f, 0
            delta = ((f, (0, 0)),)
            cur = subst(body, (delta, delta))
            for _ in range(4):
                assert lam(delta)
                cur, delta = check_round(cur), check_round(delta)
                m = check_round((m,))[0]
                assert delta == (subst(m, (0, 0)),)
                body = subst(dev(body), m)
                assert cur == subst(body, (delta, delta))
                count += 1
    print(count, "exact approximation endpoints")


def test_iterations():
    # Normalize open powers, including a function that drops its input only
    # on the second iteration. A neutral u prevents boundary contractions.
    def power(f, n, t):
        for _ in range(n):
            t = f, t
        return t

    ops = [parse(s) for s in ("λx.x", "λx.x (λp q.q)", "λx.x x",
                              "λx y.y (x (λp q.q))", "λx y.y")]
    alive = lambda f, n: bool(list(locations(nf((power(f, n, 0),))[0], 0)))
    assert alive(ops[3], 1) and not alive(ops[3], 2)
    count = 0
    for g in ops:
        for h in ops:
            f = (((g, (1, (h, 0))),),)
            for n in (1, 2, 3):
                # Close the free u and z with two binders for the named reducer.
                lhs = nf((((power(f, n, 1), 0),),))
                rhs = nf(((power(g, n, (1, power(h, n, 0))),),))
                assert lhs == rhs
                assert bool(list(locations(lhs[0][0], 0))) == (alive(g, n) and alive(h, n))
                count += 1
    print(count, "open powers, including delayed erasure")


if __name__ == "__main__":
    test_equations()
    test_projection()
    test_approximation()
    test_iterations()
