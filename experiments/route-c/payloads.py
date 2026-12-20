"""Concrete checks on the universal payload construction. No beta oracle."""
from beta import app, cone, lam, parse, steps
from orbits import apply, delta, numeral, omega, reduce_at
from patterns import tree

identity = parse("λx.x")
left, right = tree()
q = (apply(0, left, right),)
p = (apply(0, delta, q),)
r = parse("λs q.q (λy v.y y (v (λx.x)) s)")
d = parse("λd y v z.y y (v (λx.x)) (d d y v (λp.p z))")


def seed(tag):
    v = (((apply(0, apply(2, 2, tag, r, p)),),),)
    return apply(v, v, tag, r, p)


def clock(i, n):
    z = parse(numeral(i))
    for _ in range(n):
        z = ((0, z),)
    return apply(d, d, delta, q, z)


def spine(t):
    n = 0
    while app(t):
        n += 1
        t = t[0]
    return t, n


def trace(t, width, nxt):
    for w in width:
        head, n = spine(t)
        assert lam(head) and n == w
        if n == 3:
            assert lam(head[0])
        t = reduce_at(t, (0,)*(n-1))
    assert t == apply(omega, (q, identity), nxt)
    assert reduce_at(t, (0, 1), (0, 1, 0)) == apply(omega, tree(), nxt)


def check():
    assert not any(list(steps(u)) for u in [q, p, r, d])
    seeds = [seed(parse(numeral(i))) for i in range(3)]
    for s in seeds:
        trace(s, [4, 3, 2, 2, 1, 1, 2, 1], s)
    histories = [clock(i, n) for i in range(3) for n in range(4)]
    for i in range(3):
        for n in range(4):
            trace(clock(i, n), [4, 3, 2, 1], clock(i, n+1))
    seen = set()
    for t in seeds + histories:
        assert len(list(steps(t))) == 1
        c = cone(t, 80, 1600)
        assert not seen.intersection(c.parents)
        seen.update(c.parents)
    print("15 unfoldings checked by two reducers,", len(seen),
          "bounded reducts, beyond bounds UNKNOWN")

    # Apply the same exterior program to a seed and to an entry.
    # Reductions copy the argument, discard it or save it under a binder.
    cases = 0
    for op in (parse("λx k.k x x"), parse("λx k.k"), parse("λx k.k x")):
        for terminal in (seeds[2], histories[2]):
            for arg in (seeds[0], histories[0]):
                payload = (op, arg)
                t = apply(omega, payload, apply(omega, payload, terminal))
                u = reduce_at(t, (0, 1), (1, 0, 1))
                expected = reduce_at(payload, ())
                assert u == apply(omega, expected, apply(omega, expected, terminal))
                assert all(spine(q) == (delta, 3) and spine(q[1]) == (delta, 3)
                           for q in cone(u, 32, 1600).parents)
                cases += 1
    print(cases, "payload substitutions with two persistent layers checked")


if __name__ == "__main__":
    check()
