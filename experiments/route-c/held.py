"""Finite challenges to the padding and shell arguments of route-c-held.md."""
from functools import lru_cache

import beta
import reference
from check import terms
from feedback_rows import apply
from trace_width import I, K, OMEGA


def pad(t):
    if isinstance(t, int):
        return t
    if beta.lam(t):
        return ((beta.lift(pad(t[0]), 1, 1),),)
    return apply(pad(t[0]), I, pad(t[1]))


def read(t):
    if isinstance(t, int):
        return t
    if beta.lam(t):
        assert beta.lam(t[0]) and not used(t[0][0], 1)
        return (read(beta.lift(t[0][0], -1, 1)),)
    op, arg = t
    if beta.lam(op):
        return ((read(op[0]),), read(arg))
    assert beta.app(op) and op[1] == I
    return read(op[0]), read(arg)


@lru_cache(maxsize=16384)
def used(t, i):
    return t == i if isinstance(t, int) else any(used(u, i+beta.lam(t)) for u in t)


@lru_cache(maxsize=16384)
def prefix(t):
    return 1+prefix(t[0]) if beta.lam(t) and used(t[0], 0) else 0


@lru_cache(maxsize=16384)
def width(t):
    return 0 if isinstance(t, int) else max(prefix(t), *map(width, t))


def both(t):
    edges = list(beta.steps(t))
    assert edges == list(reference.steps(t))
    return edges


def check_readback():
    sources = count = 0
    for size in range(1, 9):
        for t in terms(size, 0):
            p = pad(t)
            assert read(p) == t
            sources += 1
            targets = {v for _, v in beta.steps(t)}
            for _, r in both(p):
                assert read(r) == t
                for _, s in both(r):
                    assert read(s) in targets | {t}
                    count += 1
                assert width(r) <= 1
    print(sources, "closed sources and", count, "two-step readings")


def shell():
    # Keep the actual unpadded f,g,H. Stress their open arithmetic slots
    # with a padded identity and use a returning padded W surrogate.
    f = r"(\f g p v w.f f g p (a (p {} {} {} {})) ((f f g ({} {} p) v (g f g ({} {} p))) w))"
    g = r"(\f g p.(f f g ({} {} p) (a ({} {} ({} (h h (p {} {} {} {}))))) (g f g ({} {} p))) (g f g p))"
    i, j, k, l = r"(\x.x)", r"(\u x.x)", r"(\x y.x)", r"(\x y.y)"
    omega = r"((\x.x x) (\x.x x))"
    f = f.format(i, k, i, l, j, i, j, i)
    g = g.format(j, i, j, i, omega, i, k, i, l, j, i)
    h = beta.parse(r"\h x a.{} {} {} {} (a x) ({} {} {} {})".format(f, f, g, j, g, f, g, j))
    return apply(pad(I), I, (OMEGA, apply(h, h, K)))


def stress():
    # Include reduction under each binder and paths inside an unused branch.
    t = shell()
    assert width(t) == 5
    first = both(t)
    for _, v in first:
        assert width(v) <= 5
    # Follow the initial h h and carry the argument through the unpadded shell.
    u = dict(first)[(1, 1, 0)]
    v = dict(both(u))[(1, 1)]
    assert width(v) == 5
    inner = v[1][1]
    # The body opens one full f block under the binder.
    for _ in range(5):
        path = (0,)
        node = inner[0]
        while beta.app(node[0]):
            path += (0,)
            node = node[0]
        inner = dict(both(inner))[path]
        assert width(inner) <= 5
    print(len(first), "first contractions, one full block, maximum used prefix 5")

    # Without the grammar a contraction can concatenate two used prefixes.
    p = beta.parse(r"\a b c d e.(\x.x) (\f.a b c d e f)")
    assert width(p) == 5
    assert width(both(p)[0][1]) == 6
    m = beta.parse(r"\a b c d e f.a b c d e f")
    assert width((OMEGA, m)) == 6 and not list(beta.steps(m))
    print("both unrestricted controls expose six consecutive used binders")


if __name__ == "__main__":
    check_readback()
    stress()
