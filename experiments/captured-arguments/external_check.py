"""Test both forward paths with actual lambda syntax and replay one late loss."""
from collections import Counter
from functools import lru_cache
import json

from background_check import (DELTA, I, OMEGA, ap, complete, counts, head,
                              lam, paths, steps)
from primitive_check import at, change
from sites_check import free, insert


LEFT = lam("a b", "a")
RIGHT = lam("a b", "b")
BAD = lam("x", I)
ERASER = lam("d y", ap("d", "d"))
FOREVER = ap(ERASER, ERASER)


def succ(n):
    return lam("s z", ap("s", n))


def numeral(n):
    t = RIGHT
    for _ in range(n):
        t = succ(t)
    return t


def body(b, l, r, q, n, x):
    def gap(v):
        return ap(r, succ(n), ap(l, succ(n), v))
    if b == RIGHT:
        return gap(ap(q, I, n, ap(r, n, x)))
    return ap(l, n, gap(x))


def kernel(b, l, r, q):
    return lam("n x", body(b, l, r, q, "n", "x"))


@lru_cache(None)
def program(q):
    def branch(b):
        l, r = (ap("d", "d", i) for i in (LEFT, RIGHT))
        return lam("p", kernel(b, l, r, "p"))
    v = lam("d h", ap("h", branch(LEFT), branch(RIGHT), q))
    assert not free(v) and not steps(v)
    l, r = (ap(v, v, i) for i in (LEFT, RIGHT))
    for b, t in ((LEFT, l), (RIGHT, r)):
        # The first full development commits the only initial redex.
        assert complete(t) == head(t)
        assert run(complete(t), 4) == kernel(b, l, r, q)
    return l, r


def run(t, n):
    for _ in range(n):
        u = head(t)
        assert u is not None
        t = u
    return t


def expand(t, pos, b, q, i):
    l, r = program(q)
    w = at(t, pos)
    op = l if b == LEFT else r
    assert w[0] == ap(op, numeral(i))
    # Contract the seven heads inside this exact occurrence.
    y = run(w, 7)
    assert y == body(b, l, r, q, numeral(i), w[1])
    return change(t, pos, y)


def sides(q, i):
    l, r = program(q)
    a, b = ap(l, RIGHT), ap(r, RIGHT, "a")
    p = ap(q, I, numeral(i))
    x, y = ap(a, ap(p, b)), ap(a, b)
    assert len(paths(x, "a")) == len(paths(y, "a")) == 1
    # First extend the right boundary respectively i and i+1 times.
    for j in range(i):
        x = expand(x, (1, 1), RIGHT, q, j)
    for j in range(i+1):
        y = expand(y, (1,), RIGHT, q, j)
    # Extend the left boundary into the last A of each D separately.
    for j in range(i+1):
        x = expand(x, (1, 1)*j, LEFT, q, j)
    for j in range(i):
        y = expand(y, (1, 1)*j, LEFT, q, j)
    assert x == y and len(paths(x, "a")) == 1
    return counts(x), 7*(2*i+1)


def late_code(bad):
    # The first failure is on the indicated numeral. Good outputs are inert.
    good = ap("h", DELTA, DELTA)
    def branch(i, n):
        if i == bad:
            return ap(n, lam("v", good), BAD)
        fresh = "q"+str(i)
        return ap(n, lam(fresh, branch(i+1, fresh)), good)
    return lam("h n", branch(0, "n"))


def late(bad):
    q = late_code(bad)
    _, r = program(q)
    for i in range(bad+2):
        t = ap(q, I, numeral(i))
        for _ in range(8+3*bad):
            if t in (BAD, OMEGA):
                break
            t = head(t)
        assert t == (BAD if i == bad else OMEGA)
    t = ap(r, RIGHT, "a")
    for i in range(bad+1):
        t = expand(t, (), RIGHT, q, i)
    # Exposed B_(i+1) (A_(i+1) (P_i ...)). Work only in P_i's application.
    assert paths(t, "a") and at(t, (1, 1, 0)) == ap(q, I, numeral(bad))
    u = at(t, (1, 1))
    for j in range(9+3*bad):
        if u == I:
            break
        u = head(u)
    assert u == I
    t = change(t, (1, 1), u)
    assert not paths(t, "a") and not free(t)
    return 7*(bad+1)+j


def guard(k):
    # All copies of a are under distinct operands and binder depths.
    args = [lam("w", ap("w", "a", "w")) if j % 2 else ap(OMEGA, "a")
            for j in range(k)]
    z = ap("z", *args)
    assert paths(z, "a") and not head(z)
    assert run(insert(z, {"z": FOREVER}), 2*k) == FOREVER
    # The one-operand eraser fails as soon as a reaches the second argument.
    if k >= 2:
        w = run(insert(z, {"z": BAD}), 1)
        assert paths(w, "a")
        if k == 2:
            assert head(w) == args[1] and not steps(head(w))
    return k


def main():
    c = Counter()
    codes = {
        "inert": lam("h n", ap("h", ap("h", DELTA, DELTA), "n")),
        "copy": lam("h n y", ap("y", "n", "y")),
        "nested": lam("h n y", lam("s", ap("s", "n", ap("s", "y")))),
        "late": late_code(4)
    }
    out = {}
    for name, q in codes.items():
        sizes = []
        for i in range(13):
            n, k = sides(q, i)
            sizes.append(n)
            c["pairs"] += 1
            c["head_steps"] += 2*k
            if name == "inert":
                assert run(ap(q, I, numeral(i)), 4) == ap(OMEGA, numeral(i))
        out[name] = sizes[-1]
    losses = [late(i) for i in range(13)]
    for k in range(1, 65):
        c["erased_operands"] += guard(k)
    print(json.dumps({"joins": c, "sizes_at_12": out, "late_losses": losses},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
