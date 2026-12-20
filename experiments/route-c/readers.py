"""Finite tests for the reader bound and a rotating root-active example."""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from beta import app, lam, parse, steps
from orbits import apply, delta, numeral, omega, reduce_at
from payloads import identity
from patterns import tree


def head(t, prefix=()):
    u = t
    for i in prefix:
        u = u[i]
    path = prefix
    while app(u) and not lam(u[0]):
        path += (0,)
        u = u[0]
    assert app(u) and lam(u[0])
    return reduce_at(t, path)


def roll(t, n):
    for _ in range(n):
        t = head(t)
    return t


def fields(*xs):
    # xs are closed.
    return (apply(0, *xs),)


def example(m):
    slots = ["s" + str(i) for i in range(m)]
    names = " ".join(slots)
    rot = parse(f"λu {names} k.k u " + " ".join(slots[1:] + slots[:1]))
    d = ((apply(1, 1, (0, rot)),),)
    left, right = tree()
    q = (apply(0, delta, delta, apply(0, left, right), apply(0, left, right)),)
    j = parse("λj f q.f f (λk.k (q (λx.x))" + " (j j f q)"*m + ")")
    v = apply(j, j, d, q)
    payload = (q, identity)
    assert roll(v, 3) == apply(d, d, fields(payload, *([v]*m)))
    assert not list(steps(q))
    printed = reduce_at(roll(payload, 2), (0, 1, 0), (1, 0))
    assert printed == apply(omega, tree(), tree())
    assert not list(steps(d)) and not list(steps(j))
    tags = []
    for i in range(3):
        tag = numeral(i)
        g = parse(f"λj f q a p.f f (λk.k (q (λx.x)) (j j f q a {tag})"
                  + " (a a f q)"*(m-1) + ")")
        assert not list(steps(g))
        x = apply(g, g, d, q, j, parse(tag))
        assert len(list(steps(x))) == 1
        assert roll(x, 5) == apply(d, d, fields(payload, x, *([v]*(m-1))))
        tags.append(x)
    assert len(set(tags)) == 3
    xs = [parse(numeral(i)) for i in range(m)]
    initial = t = apply(d, d, fields(payload, *xs))
    for r in range(m):
        selector = parse(f"λu {names}.{slots[(-r) % m]}")
        assert roll((t[1], selector), m+2) == xs[(-r) % m]
        t = roll(t, 2)
        # Complete the rotation in the pending state, under the outer call.
        for _ in range(m+2):
            t = head(t, (1,))
        xs = xs[1:] + xs[:1]
        assert t == apply(d, d, fields(payload, *xs))
    assert t == initial
    return d, q, j, v, tags


def calls():
    # A coefficient consumes the entire stack, preserving the NEXT call.
    for tag in map(numeral, range(3)):
        for code in ("(λi.i)", "(λi.i (λx.x x) (λx.x x))"):
            p = parse(f"λr.r (λd q a v w b.q (λi.i)) {code} {tag} (r r)")
            u = (p, p)
            assert len(list(steps(u))) == 1
            assert roll(u, 8) == ((parse(code), identity), u)


@lru_cache(None)
def fits(m, lengths):
    # Independent finite packing by assigning residual requests to child slots.
    if len(lengths) < 2:
        return True
    if 0 in lengths:
        return False
    for rest in product(range(m), repeat=len(lengths)-1):
        which = (0,) + rest
        if all(fits(m, tuple(d-1 for i, d in enumerate(lengths) if which[i] == j))
               for j in range(m)):
            return True
    return False


def check():
    calls()
    for m in range(2, 6):
        example(m)
    print("4 centre openings, 12 tagged openings and 14 rotations with two reducers")
    tested = 0
    for m in range(1, 5):
        for k in range(1, 7):
            for ds in combinations_with_replacement(range(5), k):
                assert fits(m, ds) == (sum(m**(4-d) for d in ds) <= m**4)
                tested += 1
    print(tested, "finite prefix tests, no lambda-definability inference")
    # Deliberately test equal-arity lists with unequal lengths.
    assert fits(2, (1, 2, 2)) and not fits(2, (1, 1, 3))
    assert fits(2, (1, 3, 3, 3, 3))


if __name__ == "__main__":
    check()
