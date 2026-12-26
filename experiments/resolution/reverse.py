"""Direct controls on the selector and changing print in reverse.md.

Python 3.12 without -O. Use a decoder for a finite dummy field to
exercise the selector. No fixed-class claim is inferred by enumeration.
"""
from functools import lru_cache

from heights import D, I, OMEGA, app, bind, two
from walk_words import contract, kind, redexes


def first(t):
    path = ""
    while kind(t) == "a":
        if kind(t[0]) == "l":
            return t, path
        t = t[0]
        path += "0"
    raise AssertionError("no head redex")


def pair(n):
    selector = bind("d q a v w b", ("q", I))
    for _ in range(n):
        selector = bind("x", ("x", selector))
    # Q I ->* (lambda z. Omega z)
    code = bind("j z", app("j", app("j", D, D), "z"))
    half = bind("x", app("x", selector, code, I, ("x", "x")))
    assert not redexes(half)
    return half, half


def price(t, limit):
    cost = 0
    steps = 0
    for _ in range(limit):
        if kind(t) == "a" and t[0] == OMEGA:
            return t, cost, steps
        (a, b), path = first(t)
        free = a == I or b == I or two(a) or two(b)
        cost += int(not free)
        steps += 1
        t = contract(t, path)
    raise AssertionError("head cutoff")


def check_delays():
    for n in range(41):
        t = pair(n)
        end, cost, steps = price(t, 200)
        assert end == (OMEGA, t)
        assert cost == 2 * n + 2 and steps == 2 * n + 12
        # The same head delays are not charges when the pending
        # binders all receive identity arguments.
        lighter = t
        for _ in range(n):
            lighter = (bind("w", lighter), I)
        other, paid, longer = price(lighter, 300)
        assert other == end and cost == paid and longer == steps + n
    return n + 1


def menu(prices):
    # For this finite table try every old and printed branch and every
    # initial depth through 11. Include paths that take another print
    # before paying for the current one.
    @lru_cache(None)
    def paths(h, k, p):
        fee = p if k == 0 else 0
        if h == 0:
            # A positive remaining exponent already exposes a field.
            # The terminal path exists with zero extra expenditure.
            return {fee}
        rest = paths(h-1, max(0, k-1), p).copy()
        for i, q in enumerate(prices):
            rest.update(paths(h-1, i, q))
        return {fee + v for v in rest}

    tests = 0
    for h in range(9):
        for k in range(12):
            for p in (1, 2, 4, 17):
                values = paths(h, k, p)
                assert values
                assert all(x <= (h+1) * max((p,) + prices[:h]) for x in values)
                tests += 1
    # A print longer than the remaining depth is no shortcut. A
    # cheaper initial solution alone gives no bound independent of
    # the prices of entries in the prefix.
    assert paths(0, 1, 1) == {0}
    assert paths(1, 10, 1) == {0, prices[0]}
    assert max(paths(3, 0, 1)) <= 4 * max(prices[:3])
    return tests


if __name__ == "__main__":
    print("selectors", check_delays())
    print("budgets", sum(menu(t) for t in (
        (1, 1, 1, 9999, 2, 3, 4, 8, 99999),
        (999, 13, 51, 949, 7, 1, 1, 41, 5),
        (2, 7, 29, 71, 100, 235, 380, 520, 800))))
