"""Stress the three history substitutions. Run from the root with Python 3.12."""
from beta import app, cone, lam, parse, size, steps
from patterns import D as TREE_D, E, H, tree, visible
from probe import I
import reference


def apply(fn, *args):
    for arg in args:
        fn = fn, arg
    return fn


def contract(term, path):
    """Check a selected contraction using two independent substitutions."""
    out = next(t for p, t in steps(term) if p == path)
    named, _ = reference._named(term, [], 0)
    assert out == reference._debruijn(reference._contract(named, path), [])
    return out


def head_steps(term, n):
    for _ in range(n):
        cursor, path = term, ()
        while app(cursor) and not lam(cursor[0]):
            cursor, path = cursor[0], path + (0,)
        assert app(cursor) and lam(cursor[0])
        term = contract(term, path)
    return term


def uses(t, depth=0):
    if isinstance(t, int):
        return t == depth
    return any(uses(c, depth + lam(t)) for c in t)


def relevant(t):
    """True when every binder is used."""
    if isinstance(t, int):
        return True
    return (not lam(t) or uses(t[0])) and all(map(relevant, t))


def tagged(op, tag):
    # Θ f = (λr t.f (r r t)) (λr t.f (r r t)) tag.
    half = (op, apply(1, 1, 0)),
    return apply((half,), (half,), tag)


def check_product():
    # Mixed arguments §§4–7 at 74a2f837. Its F is half, its G is op.
    i = "(λa u d h v r f.u a a a (d d h v r f h d))"
    t = "(u a (u a z a z) a (u a z a z))"
    j = f"(λa u w x y z.u a (u x w x w) a (u {t} y {t} y))"

    def s(x):
        return f"({x} {x} {i} {x} {i} {x} {i} {x})"

    d = f"(λd b.b {s('d')} (d d {j}))"
    hold = f"(l l g {i} {i} {i} {i} {i} t)"
    leaf = f"(λl g p q r s h t.g g {j} {s('g')} {hold} {s('g')} {hold})"
    driver, code, step, b, atom = map(parse, (d, i, j, s(d), leaf))

    def u(x, y, z, w):
        return apply(driver, driver, step, x, y, z, w)

    def k(x, y):
        return u(b, x, b, y)

    def c(x, y):
        return u(x, y, x, y)

    def half(x):
        return k(x, x)

    def op(x):
        return half(half(x))

    def mix(x, y):
        return c(x, half(y))

    a = apply(atom, atom, driver, *([code]*5), b)
    assert relevant(b) and relevant((op(0),))
    assert not relevant(atom) and not relevant(a)
    assert head_steps(b, 9) == half(b)
    assert head_steps(a, 8) == half(a)
    x, y, z, w = [parse("λa b c d."+v) for v in "abcd"]
    assert head_steps(u(x, y, z, w), 8) == k(c(y, x), c(op(w), z))
    # A literal operator equality, inside the lambda on the right.
    binary = ((mix(1, 0),),)
    assert head_steps((binary, b), 1) == (op(0),)
    # At the other axis use half(b) = b and op(b) = b. The root
    # turn of c(x,b) leaves a single op(b) in the fourth child.
    assert head_steps(c(x, b), 8) == k(c(b, x), c(op(b), x))
    assert k(c(b, x), c(b, x)) == op(x)
    choice = tagged((op(0),), E)
    assert relevant((tagged((op(0),), 0),))
    assert not relevant(choice)
    assert head_steps(choice, 2) == ((op(0),), choice)
    print("checked 9/8/8 steps at b, a, U, both axes and the tagged choice")


def check_tree():
    # A second operator with ubiquitous subterms and a moving pair.
    b = apply(TREE_D, TREE_D, (E, tree()))
    f = (apply(H, 0, b),)
    tag = parse("λs t.t")
    a = tagged(f, (E, tag))
    assert head_steps(b, 2) == apply(H, b, b)
    assert head_steps(a, 3) == apply(H, a, b)
    assert head_steps(apply(H, b, a), 3) == apply(H, a, b)
    total = 0
    for root, expected in [(b, False), (a, True)]:
        for r in cone(root, limit=60, nodes=3*size(root)).parents:
            assert (tag in visible(r)) == expected
            assert list(steps(r)) == list(reference.steps(r))
            total += 1
    print(total, "reducts checked for visible markers on the tree control")


def check_histories():
    # A fixed point 0, a 2-cycle and a forward ray starting at 3.
    # Test the arithmetic of a first reply at s. The finite tests
    # cannot prove the existence of a protected history in lambda-beta.
    def orbit(x, n):
        if x == 0:
            return 0
        if x in (1, 2):
            return 1 + ((x-1+n) % 2)
        return x+n

    checks = 0
    translated = 0
    for s in range(16):
        for i in range(s+1):
            # For (1) choose a history alternating around the cycle.
            # The terminal must use s-i, not the absolute stage s.
            for witness in [1, 2]:
                reply = orbit(witness, (s-i) % 2)
                assert orbit(reply, s-i) == witness
                translated += 1
            for period in range(1, 9):
                start = orbit(3, s-i)
                assert orbit(start, period) != start
                checks += 1
    assert orbit(1, 2) == 1 and orbit(1, 1) != 1
    # Failure control for cancelling an eventual hit without injectivity.
    collapse = {0: 0, 1: 0}
    assert collapse[collapse[1]] == collapse[1] != 1
    assert orbit(orbit(1, 3), 3-1) != 1
    print(checks, "period cases,", translated, "terminal offsets and failure controls")


if __name__ == "__main__":
    check_product()
    check_tree()
    check_histories()
