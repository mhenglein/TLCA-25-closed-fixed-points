"""Complete developments with a bound on intermediate results.

In particular stop BEFORE producing an exponentially large substitution.
A truncated path can supply a positive witness but never a negative verdict.
"""
from functools import cache


class Limit(Exception):
    pass


def size(t):
    if isinstance(t, int):
        return 1
    if len(t) == 1:
        return 1 + size(t[0])
    return 1 + size(t[0]) + size(t[1])


def shift(t, by, depth=0):
    if not by:
        return t
    if isinstance(t, int):
        return t + by if t >= depth else t
    if len(t) == 1:
        return (shift(t[0], by, depth + 1),)
    return shift(t[0], by, depth), shift(t[1], by, depth)


def plug(t, arg, length, cap):
    """Capture-avoiding top substitution. Charge each result node once."""
    rest = cap

    @cache
    def lifted(depth):
        return shift(arg, depth)

    def go(u, d):
        nonlocal rest
        rest -= length if u == d else 1
        if rest < 0:
            raise Limit
        if isinstance(u, int):
            return lifted(d) if u == d else u - (u > d)
        if len(u) == 1:
            return (go(u[0], d + 1),)
        return go(u[0], d), go(u[1], d)

    return go(t, 0), cap - rest


def dev(t, cap=1000):
    """Return (result, size), or raise Limit on a large intermediate tree."""
    if isinstance(t, int):
        return t, 1
    if len(t) == 1:
        a, n = dev(t[0], cap)
        if n + 1 > cap:
            raise Limit
        return (a,), n + 1
    f, x = t
    if isinstance(f, tuple) and len(f) == 1:
        b, _ = dev(f[0], cap)
        u, k = dev(x, cap)
        return plug(b, u, k, cap)
    a, m = dev(f, cap)
    b, n = dev(x, cap)
    if m + n + 1 > cap:
        raise Limit
    return (a, b), m + n + 1


def path(t):
    n = size(t)
    for i in range(10):
        yield t
        if i == 9 or n > 250:
            return
        try:
            u, n = dev(t)
        except Limit:
            return
        if u == t:
            return
        t = u


def erase(f, powers=4):
    a, b = 0, (0,)
    for k in range(1, powers + 1):
        a, b = (f, a), (f, b)
        left = set(path(a))
        if any(t in left for t in path(b)):
            return 'erase' + str(k)
    return None
