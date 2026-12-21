"""Unshared excursions and literal arity controls for §§121–124."""
from collections import Counter
from itertools import product
from cuts import I, O, D, app, lam, visits, at, named_step
from replay import step
from unused_state import rep


stats = Counter()


def beta(t, path=()):
    u = step(t, path)
    assert u == named_step(t, path)
    stats["contractions"] += 1
    return u


def half(n, s, g, mode, tamper=False):
    # The last binder d is variable 0. The other binders are n,...,1.
    args = list(reversed(range(1, n+1)))
    if mode == "rotate":
        args = args[1:] + args[:1]
    elif mode == "driver":
        args = [0]*n
    elif mode == "diverge":
        args = [O]*n
    tail = app(g, 0) if tamper else 0
    return lam(n+1, rep(s, g, app(0, *args, tail)))


def initial(n):
    return [lam(n+1, i+1) for i in range(n)]


def progress(n, s, g, mode):
    b = half(n, s, g, mode)
    xs = initial(n)
    t = app(b, *xs, b)
    for i in range(n+1):
        assert t[1] == b
        p = (0,)*(n-i)
        assert at(t, p)[0] == lam(n-i+1, at(t, p+(0,)*(n-i+2)))
        t = beta(t, p)
        stats["supplies"] += 1
    if mode == "rotate":
        xs = xs[1:] + xs[:1]
    elif mode == "driver":
        xs = [b]*n
    elif mode == "diverge":
        xs = [O]*n
    nxt = app(b, *xs, b)
    assert t == rep(s, g, nxt)
    if g == I:
        for _ in range(s):
            t = beta(t)
        assert t == nxt
    else:
        for j in range(s):
            assert beta(t, (1,)*j+(0,)) == t
    stats["rounds"] += 1


def lengths(n, mode):
    b = half(n, 0, I, mode)
    u = app(b, *initial(n), b)
    for p in range(3):
        u = app(I, u)
    active = []
    r = 0
    for i, event in enumerate(visits(u, 4000)):
        if event.kind == "push":
            assert event.height == len(active)
            active.append(i)
        if event.kind == "pop":
            start = active.pop()
            if not active:
                if r < 3:
                    assert i-start+1 == 2
                else:
                    assert i-start+1 == r-3+2*(n+1)
                    stats["outer"] += 1
                r += 1
                if r == 33:
                    break
    assert r == 33, "UNKNOWN outer prefix"


def machine(t, cap, turns):
    # Unshared lookup with one free argument f. Continue after each
    # unary f head, and stop at the first non-unary f.
    stack = []
    env, seen = (), []
    for _ in range(cap):
        if t == -1:
            seen.append(len(stack))
            if len(stack) != 1 or len(seen) == turns:
                return seen
            t, env = stack.pop()
        elif isinstance(t, int):
            t, env = env[t]
        elif len(t) == 1:
            assert stack
            e = stack.pop()
            env, t = (e,)+env, t[0]
        else:
            stack.append((t[1], env))
            t = t[0]
    raise AssertionError("UNKNOWN free run")


def miss(n, s, mode):
    # An extra f at the final d is invisible when f=I. At open f it
    # breaks the one-operand requirement as soon as that d is used.
    good = half(n, s, -1, mode)
    bad = half(n, s, -1, mode, True)
    assert beta(half(n, s, I, mode, True), (0,)*(n+1)+(1,)*(s+1)) == half(n, s, I, mode)
    assert machine(app(good, *initial(n), good), 4000, 23) == [1]*23
    assert machine(app(bad, *initial(n), bad), 4000, 23) == [1]*(2*s)+[n+2]
    # Only tamper on the right. The loss happens one round later.
    assert machine(app(good, *initial(n), bad), 4000, 23) == [1]*(3*s)+[n+2]
    stats["good"] += 1
    stats["bad"] += 2


def frequencies():
    # Compare direct prefixes of rotations to k=multiples of s * period.
    for n in range(1, 8):
        for s in range(1, 5):
            b = half(n, s, O, "rotate")
            t = first = app(b, *initial(n), b)
            times = set()
            for i in range(1, 2*n+1):
                for j in reversed(range(n+1)):
                    t = beta(t, (0,)*j)
                t = at(t, (1,)*s)
                if t == first:
                    times.add(i*s)
            assert times == {n*s, 2*n*s}
            stats["rotations"] += 1
    for s in range(1, 7):
        assert half(0, 0, O, "none") == D
        driver = half(0, s, I, "none")
        for _ in range(s):
            driver = beta(driver, (0,))
        assert app(driver, driver) == O
        stats["erased"] += 1


def run():
    for n, mode in product(range(6), ("same", "rotate", "driver", "diverge")):
        lengths(n, mode)
        for s in range(1, 5):
            for g in (I, O):
                progress(n, s, g, mode)
            miss(n, s, mode)
    frequencies()


if __name__ == "__main__":
    run()
    print(dict(sorted(stats.items())))
