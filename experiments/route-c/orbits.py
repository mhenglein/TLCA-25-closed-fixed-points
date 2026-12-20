"""Concrete reductions for route-c-orbits.md. Finite cones do not prove separation."""
from beta import app, cone, lam, parse, steps
import reference


def apply(fn, *args):
    for arg in args:
        fn = (fn, arg)
    return fn


def numeral(i):
    return "(λ" + "x " * i + "u.u)"


delta = parse("λd.d d")
omega = (delta, delta)
r = parse("λs q.q q s")


def seed(i):
    v = parse(f"λv p f.f (v v {numeral(i)} (λs q.q q s) (λd.d d))")
    return apply(v, v, parse(numeral(i)), r, delta)


def code(i):
    return parse(f"λd x s.(λu.u u)(λu.u u) (d d x (λk.k {numeral(i)} x s))")


def state(i, x, s):
    return apply(code(i), code(i), x, s)


def stream(i, y):
    a = parse(f"λd y k.k {numeral(i)} y (d d y)")
    return apply(a, a, y)


def prefix(i, x, s):
    return (apply(0, parse(numeral(i)), x, s),)


def reduce_at(t, *paths):
    for p in paths:
        nxt = dict(steps(t))[p]
        assert nxt == dict(reference.steps(t))[p]
        t = nxt
    return t


def unfold(t):
    return reduce_at(t, (0, 0), (0,), ())


def contains(t, u):
    return t == u or (isinstance(t, tuple) and any(contains(v, u) for v in t))


def closed(t, depth=0):
    if isinstance(t, int):
        return t < depth
    return all(closed(u, depth + lam(t)) for u in t)


def closed_apps(t):
    if app(t) and closed(t):
        yield t
    if not isinstance(t, int):
        for u in t:
            yield from closed_apps(u)


def check_sites():
    # Check only stage syntax here. Dummy normal code need not wait.
    b = parse("λd c n.c (λs.s) c n d")
    x, y = (apply(b, b, parse(numeral(0)), parse(numeral(j))) for j in (1, 2))
    count = 0
    for i in range(3):
        s = stream(i, y)
        for _ in range(4):
            t = state(i, x, s)
            allowed = {x, y, omega, t}
            for _ in range(3):
                t = (omega, t)
                allowed.add(t)
            sites = set(closed_apps(t))
            assert allowed <= sites
            for u in sites - allowed:
                # Every other closed application must expose a binder.
                for _ in range(4):
                    if lam(u):
                        break
                    u = next(steps(u))[1]
                assert lam(u)
            count += len(sites)
            s = prefix(i, x, s)
    print(count, "closed application sites checked across 12 stage displays")


def checks():
    a, b = seed(0), seed(1)
    for t in (a, b):
        assert reduce_at(t, (0, 0, 0), (0, 0), (0,), (0,), ()) == (omega, t)
        assert all(contains(q, t[0][0][0]) for q in cone(t, 96, 450).parents)
    old = set()
    count = 0
    for i in range(3):
        # Normal inputs stand in for distinct permanent replies here.
        for x, y in ((a, b), (parse(numeral(4)), parse(numeral(5)))):
            s = stream(i, y)
            assert reduce_at(s, (0,), ()) == prefix(i, y, s)
            for _ in range(3):
                t = state(i, x, s)
                s = prefix(i, x, s)
                assert unfold(t) == (omega, state(i, x, s))
                value = state(i, t, stream(i, t))
                assert unfold(value) == reduce_at((omega, value), (1, 1, 0), (1, 1))
                count += 1
                if x != a:
                    c = cone(t, 100, 500)
                    assert all(contains(q, (code(i), code(i))) for q in c.parents)
                    assert not old.intersection(c.parents)
                    old.update(c.parents)
    print(count, "history unfoldings and fixed joins replayed by two reducers")
    print(len(old), "bounded reducts, no collision. Outside bounds UNKNOWN")


if __name__ == "__main__":
    check_sites()
    checks()
