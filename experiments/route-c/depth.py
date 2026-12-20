"""Falsify the masking rule and stress the stopping argument in route-c-depth."""
from itertools import product

from beta import app, parse, subst
from check import terms
from probe import I, OMEGA
from reference import steps


def mask(t):
    """Opaque argument of literal Omega. Preserve arity."""
    if app(t) and t[0] == OMEGA:
        return (OMEGA, I)
    return t if isinstance(t, int) else tuple(map(mask, t))


def observations(t):
    return {mask(t)} | {mask(u) for _, u in steps(t)}


def check_mask():
    # Substitution may both build a fresh Omega and hide a beta redex.
    delta = parse("λx.x x")
    fills = (I, delta, OMEGA, (I, I), (OMEGA, I))
    count = 0
    for size in range(1, 7):
        for body in terms(size, 1):
            for arg in fills:
                x = subst(body, (OMEGA, arg))
                y = subst(body, (OMEGA, I))
                assert mask(x) == mask(y)
                assert observations(x) == observations(y)
                count += 1
    for body in (((0, delta), 0), (0, (I, 0)), ((0, 0), (OMEGA, 0))):
        for arg in fills:
            src = ((body,), arg)
            target = subst(body, arg)
            assert ((), target) in set(steps(src))
            assert mask(target) in observations(mask(src))
    assert mask((OMEGA, I)) != mask(((OMEGA, I), I))
    assert mask(OMEGA) != mask((OMEGA, I))
    # Omitting the new mask after contraction gives the wrong test.
    a = (((0, delta), (OMEGA, I)),)
    assert subst(a[0], delta) != mask(subst(a[0], delta))
    print("same masked one-step outcomes including stuttering", count)


def check_stop():
    # At a first detection n, the claimed index i may be ANY i <= n.
    # Test all maps with distinguished base 0 on four symbols.
    safe = unsafe = 0
    for tail in product(range(4), repeat=3):
        f = (0,) + tail
        for reply in range(1, 4):
            x = reply
            for _ in range(10):
                if 0 not in tail:
                    assert x != 0
                    safe += 1
                elif x == 0:
                    unsafe += 1
                x = f[x]
    assert unsafe
    # With reflection but without the lambda recovery theorem a cycle
    # can survive. Stopping alone only keeps the orbit off the base.
    f = (0, 2, 1)
    assert f[f[1]] == 1 and f[1] != 0
    print("safe stop positions", safe, "unsafe hits without reflection", unsafe)


if __name__ == "__main__":
    check_mask()
    check_stop()
