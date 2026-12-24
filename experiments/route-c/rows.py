"""Bounded attempts to break the two-row argument. No equality oracle."""
from itertools import product
from beta import app, lam, parse, steps, subst
from probe import I, OMEGA
import reference


def apply(t, *args):
    for u in args:
        t = (t, u)
    return t


def spine(t):
    args = []
    while app(t):
        args.append(t[1])
        t = t[0]
    return t, args[::-1]


def wh(t):
    head, args = spine(t)
    assert args and lam(head)
    return apply(subst(head[0], args[0]), *args[1:])


D = parse("λr q.q (λx y.x y) (λx.x) (λx.x) (λx.x) "
          "(q (λx y.x y) (λu v w.u w (v w)) (λx y.x) (λx.x) r (r r q))")
T0 = parse("λh.h (λx.x)")
s = "(λh.t h (λx.x))"


def row(tag):
    # A dummy selection in the same normal shell. The two supplied
    # arguments are the guarded operator and a varying argument function.
    code = "(λx.x)"  # opaque input to the second frame in this check
    whole = "(λx r.r D (p p q r ZERO (r x) (q p q r ZERO)))"
    name = "(λu r.r D (p p q r ZERO (r (t I CODE u)) (q p q r ZERO)))"
    raw = "(t I (λc w.c) (t I (λf b.f) WHOLE NAME) TAG)"
    raw = raw.replace("WHOLE", whole).replace("NAME", name).replace("CODE", code)
    raw = raw.replace("I", "(λx.x)").replace("TAG", tag)
    raw = raw.replace("ZERO", "(λh.h (λx.x))")
    raw = raw.replace("D", "(λd e.e (λx y.x y) (λx.x) (λx.x) (λx.x) "
                      "(e (λx y.x y) (λu v w.u w (v w)) (λx y.x) (λx.x) d (d d e)))")
    f = parse(f"λp q a t w v.p p q a t (a {raw}) ((p p q a {s} w (q p q a {s})) v)")
    g = parse(f"λp q a t.p p q a {s} (a {raw}) (q p q a {s}) (q p q a t)")
    assert not list(steps(f)) and not list(steps(g))
    return f, g


def stops():
    rows = [row(t) for t in ("(λx.x)", "(λx.x x)", "(λx.x x x)")]
    assert len({f for f, _ in rows}) == len(rows)
    assert len({g for _, g in rows}) == len(rows)
    # r can have any behavior. It is passed even if it is a binder.
    total = 0
    for (f, g), r, x in product(rows, (I, OMEGA, D), (I, OMEGA)):
        tail = apply(g, f, g, r, T0)
        stage = apply(f, f, g, r, T0, (r, x), tail)
        for _ in range(3):
            for n in range(6, 0, -1):
                head, args = spine(stage)
                assert len(args) == n and lam(head)
                if n == 6:
                    assert head == f and args[:4] == [f, g, r, T0]
                if n == 4:
                    assert args[1] == T0 and args[1] != g
                stage = wh(stage)
                total += 1
    print("normal guarded shells and head stops", total)


def saturation():
    # Markers h and b are the two outer parameters, even under binders.
    op = "(λx r.r d (h x r))"
    name = "(λu r.r d (b u r))"

    def check(t, depth):
        head, args = spine(t)
        if head in (depth + 2, depth + 1):
            assert len(args) >= 2
        if lam(head):
            check(head[0], depth + 1)
        for u in args:
            check(u, depth)

    seen = set()
    for p in ("f", "n", "f n", "f f", "λr.f (n r) r", "n f", "f n f n",
              "(λv.v v) (λx.f (x x))", "(λu v.u v v) n f",
              "λx.f (n (n x)) x", "n (λx.n (f x))", "λx.n (n x) (n x)"):
        seen.add(parse(f"λh b d.(λf n.{p}) {op} {name}"))
    for _ in range(4):
        seen |= {u for t in seen for _, u in reference.steps(t)}
    for t in seen:
        check(t[0][0][0], 0)
    print("marked head arities after arbitrary contractions", len(seen))


def schedules():
    # At the constant named oracle: no return, default, protected, other.
    def allowed(word, require_nonprotected=True):
        prior = False
        for x in word:
            if prior and x in "PT":
                return False
            prior |= x in ("ST" if require_nonprotected else "SPT")
        return True

    valid = [w for w in product("-SPT", repeat=7) if allowed(w)]
    assert max(w.count("T") for w in valid) == 1
    assert allowed("PPPPPPP") and not allowed("PPPPPPP", False)
    both = [w for w in valid if all(set(w[i+1:]) <= set("-P")
                                    for i, x in enumerate(w) if x == "P")]
    assert all("P" not in w or "T" not in w for w in both)
    assert max(w.count("T") for w in both) == 1
    print("seven-row schedules, trigger alone and with exit", len(valid), len(both))


def returns():
    # Test the cancellation conclusion on every permutation of four items.
    from itertools import permutations
    checks = 0
    for f in permutations(range(4)):
        for source in range(4):
            y = source
            for _ in range(9):
                y = f[y]
                if f[y] == y:
                    assert source == y
                checks += 1
    # Without injectivity the initial source could be transient.
    f = (0, 0)
    assert f[f[1]] == f[1] != 1
    print("positive shifts at permutation inputs", checks)


def incompatible():
    # A free z can be any closure, including one that calls the binder.
    # Test under an extra binder so even those substitutions are closed.
    seen = set()
    for n in (0, 1, 3, 4):
        body = "r" + " (z r)" * n
        for arg in ("x", "λu.x u", "λu.u u", "(λa.a a) (λa.a a)"):
            t = parse(f"λx.(λz r.{body}) ({arg})")
            seen.add((n, (wh(t[0]),)))
    for _ in range(3):
        seen |= {(n, u) for n, t in seen for _, u in reference.steps(t)}
    for n, t in seen:
        head, args = spine(t[0][0])
        assert head == 0 and len(args) == n != 2
    # Checking a single filling instead of the open variable is unsound.
    identity = parse("λz.z")
    field = parse("λr.r (λx.x) (λx.x)")
    assert wh((identity, I)) == I and wh((identity, field)) == field
    print("incompatible reference results under substitution", len(seen))


if __name__ == "__main__":
    stops()
    saturation()
    schedules()
    returns()
    incompatible()
