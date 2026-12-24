"""Bounded attacks on the projected delay and the two-coordinate test."""
from itertools import product
from beta import app, lam, parse, subst
from clocks import dev
from probe import I, OMEGA
import reference


def head(t):
    args = []
    while app(t):
        args.append(t[1])
        t = t[0]
    assert args and lam(t)
    t = subst(t[0], args.pop())
    for x in reversed(args):
        t = t, x
    return t


def delay(n):
    names = " ".join(f"s{i}" for i in range(n))
    identities = " (λx.x)" * n
    half = parse(f"λ{names} d b.b (d{identities} d b)")
    t = half
    for _ in range(n):
        t = t, I
    return t, half


def check_prefix():
    # Permit all internal contractions of G,t for three rounds. The
    # partial parallel relation here includes identity and all beta choices.
    def rounds(t):
        if lam(t):
            return {(u,) for u in rounds(t[0])}
        if not app(t):
            return {t}
        out = set(product(rounds(t[0]), rounds(t[1])))
        if lam(t[0]):
            out |= {subst(f[0], x) for f, x in out}
        return out

    count = 0
    g = parse("λx c.c ((λi.i) x) (λz a.a (x (λu v.v) (λb d.d z)))")
    for n in range(3):
        t = ((delay(n), g), RIGHT), (I, OMEGA)
        seen = {t}
        for j in range(n + 1):
            # Disallow a binder even with simultaneous work inside G,t.
            assert all(not lam(u) for u in seen)
            seen = {v for u in seen for v in rounds(u)}
            count += len(seen)
        assert all(not lam(u) for u in seen)
        assert dev(t) in seen
    print("parallel prefix states", count)


RIGHT = parse("λx y.y")
F = "(λp q r y u.p p q r (a (r (λb c d.b))) ((p p q (r (λb c d.d)) y (q p q (r (λb c d.d)))) u))"
G = "(λp q r.(p p q (r (λb c d.d)) (a (r (λb c d.c))) (q p q (r (λb c d.d)))) (q p q r))"
ROW = parse(f"λx c.c ((λi.i) x) (λz a.{F} {F} {G} ((λj.j) z) (a (x (λu v.v) (λb d.d z))) ({G} {F} {G} ((λj.j) z)))")


def check_projection():
    # Precompute inside either component, including pending list binders.
    variants = {ROW}
    for _ in range(3):
        variants |= {u for t in variants for _, u in reference.steps(t)}
    count = 0
    for n, g, t in product((0, 1, 4), variants, (I, OMEGA)):
        rec = delay(n), g
        u = (rec, RIGHT), t
        for _ in range(n + 2):
            u = head(u)
        assert u == (((g, rec), RIGHT), t)
        for _ in range(5):
            u = head(u)
        assert lam(u)
        # sigma(t) = lambda b d. d t, both arguments and rec are closed
        sigma = (((0, t),),)
        child = ((rec, RIGHT), sigma)

        def occurrences(r):
            if r == child:
                return 1
            return 0 if isinstance(r, int) else sum(map(occurrences, r))
        assert occurrences(u) == 1
        count += 1
    print("projected old calls after internal work", count)


def test_rows():
    # Local table with named A,B and extra X. Only simultaneous periodic
    # answers constrain both first projections. '-' denotes no return.
    n = 0
    allowed = set()
    for p, q, right in product("-ABX", "-ABX", "-dy"):
        if p != "-" and q != "-" and (p != q or p == "X"):
            continue
        fixed = p != "-" and right != "-"
        new = fixed and (p == "X" or right != "d")
        if new and q != "-":
            assert right == "y"
        if new and right == "d":
            assert p == "X" and q == "-"
        if new:
            allowed.add((p, q, right))
        n += 1
    # A period in the second projection alone provides no constraint.
    assert ("X", "-", "d") in allowed
    assert ("A", "A", "y") in allowed
    print("admissible test patterns", n)


if __name__ == "__main__":
    check_prefix()
    check_projection()
    test_rows()
