"""Two checks on canonical exteriors. All index terms are opaque at type I.

One side reduces actual de Bruijn syntax for the typed exterior, using a
partially developed rank on Y. A separate tree recursion has no variables,
substitution or beta reduction. Only the finite experiments use random choices.
"""
from functools import cache
import random


pool = []


@cache
def mk(tag, *args):
    i = len(pool)
    pool.append((tag, *args))
    return i


def v(i):
    return mk("v", i)


def lam(t, n=1):
    for _ in range(n):
        t = mk("l", t)
    return t


def app(t, *args):
    for x in args:
        t = mk("a", t, x)
    return t


idx, new, old = map(mk, ("idx", "new", "old"))


def initial(p):
    # A f g i u r = f i new (f i u (g i) r)
    # B f g i     = f i new (g i) (g i)
    # Erase complete arguments of index type even under the binder for i.
    a = lam(app(v(4), idx, new, app(v(4), idx, v(1), app(v(3), idx), v(0))), 5)
    b = lam(app(v(2), idx, new, app(v(1), idx), app(v(1), idx)), 3)

    def ff(g):
        return app(mk("F", p), lam(app(a, v(0), shift(g, 0, 1))))

    gg = app(mk("G", p), lam(app(b, ff(v(0)), v(0))))
    return app(ff(gg), idx, old, app(gg, idx))


@cache
def shift(m, depth, extra):
    k, *a = pool[m]
    if k == "v":
        return v(a[0] + extra) if a[0] >= depth else m
    if k == "l":
        return lam(shift(a[0], depth+1, extra))
    if k == "a":
        return app(*(shift(x, depth, extra) for x in a))
    return m


@cache
def subst(m, n, depth=0):
    k, *a = pool[m]
    if k == "v":
        if a[0] == depth:
            return shift(n, 0, depth)
        return v(a[0]-1) if a[0] > depth else m
    if k == "l":
        return lam(subst(a[0], n, depth+1))
    if k == "a":
        return app(*(subst(x, n, depth) for x in a))
    return m


def expose(k, p):
    assert p > 0
    return lam(app(v(0), app(mk(k, p-1), v(0))))


def par(m, paid, toss):
    k, *a = pool[m]
    if k in {"F", "G"} and paid and a[0] and toss():
        return expose(k, a[0])
    if k == "l":
        return lam(par(a[0], paid, toss))
    if k == "a":
        u, t = a
        if pool[u][0] == "l" and toss():
            return subst(par(pool[u][1], paid, toss), par(t, paid, toss))
        return app(par(u, paid, toss), par(t, paid, toss))
    return m


@cache
def refill(m, p):
    k, *a = pool[m]
    if k in {"F", "G"}:
        assert a[0] == 0
        return mk(k, p)
    if k == "a":
        return app(*(refill(x, p) for x in a))
    if k == "l":
        return lam(refill(a[0], p))
    return m


@cache
def normal(m):
    k, *a = pool[m]
    if k in {"F", "G"} and a[0]:
        return normal(expose(k, a[0]))
    if k == "l":
        return lam(normal(a[0]))
    if k == "a":
        l = normal(a[0])
        if pool[l][0] == "l":
            return normal(subst(pool[l][1], a[1]))
        return app(l, normal(a[1]))
    return m


def parts(m):
    args = []
    while pool[m][0] == "a":
        _, m, t = pool[m]
        args.append(t)
    return m, args[::-1]


def binders(m, n):
    for _ in range(n):
        assert pool[m][0] == "l"
        m = pool[m][1]
    return m


@cache
def inspect(m, is_tail=False):
    h, a = parts(m)
    if pool[h] == ("G", 0):
        assert is_tail and len(a) == 2 and a[1] == idx
        hd, args = parts(binders(a[0], 2))
        assert pool[hd] == ("F", 0) and len(args) == 5
        assert args[4] == app(v(1), idx)
        return None
    assert pool[h] == ("F", 0)
    assert len(a) == 4 + is_tail and a[1] == idx and a[2] in {old, new}
    hd, args = parts(binders(a[0], 4))
    assert hd == v(3) and args[:2] == [idx, new] and len(args) == 3
    k, inner = parts(args[2])
    assert k == v(3) and inner[:2] == [idx, v(1)] and inner[3:] == [v(0)]
    stage = (a[2] == old, inspect(a[3], True))
    return (stage, inspect(a[4], True)) if is_tail else stage


def independent(n):
    def front(k, mark, last, g):
        if not k:
            return (mark, last)
        child = front(k-1, mark, g, g)
        return front(k-1, False, (child, last), g)

    g = None
    for _ in range(n):
        g = (front(n, False, g, g), g)
    return front(n, True, g, g)


def stats(stage):
    count, marks = 1, int(stage[0])
    xs = stage[1]
    while xs is not None:
        child, xs = xs
        c, m = stats(child)
        count += c
        marks += m
    return count, marks


def width(m):
    t = inspect(m)[1]
    count = 0
    while t is not None:
        _, t = t
        count += 1
    return count


def main():
    seed = 281819
    rng = random.Random(seed)
    passed = 0
    for p in range(4):
        base = initial(p)
        finish = normal(base)
        tree = inspect(finish)
        assert tree == independent(p)
        count, marks = stats(tree)
        assert count == 2**p * (2**p + 1)**p and marks == 1
        assert width(finish) == 2*p
        # The second set of ranks counts new work, including under binders.
        for r in range(3):
            assert width(normal(refill(finish, r))) == 2*p + 2*r
        tests = 24
        print("rank", p, "nodes", count, "marked", marks, "top tail", width(finish))
        for _ in range(tests):
            cur = base
            for i in range(p+1):
                for _ in range(rng.randrange(5)):
                    cur = par(cur, False, lambda: rng.random() < 0.6)
                if i < p:
                    cur = par(cur, True, lambda: rng.random() < 0.6)
            assert normal(cur) == finish
            passed += 1
    print("PASS", passed, "schedules, seed", seed, "and 12 further tail widths")


if __name__ == "__main__":
    main()
