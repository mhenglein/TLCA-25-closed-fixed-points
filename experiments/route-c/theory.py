"""Falsification controls for route-c-theory.md. No infinite search."""
from beta import parse, subst, steps
from check import terms
from inert import contract
from copy_patterns import get

I = parse('λa.a')
delta = parse('λx.x x')
omega = delta, delta
d = ((omega, (0, 0)),)
p = d, d
a = omega, I
b = omega, a


def prefix(n, t):
    for _ in range(n):
        t = omega, t
    return t


def check_ports():
    # Keep one free name on the unfilled arm. Every exterior step
    # commutes with both fillings. Check capture under nested binders.
    instances = edges = 0
    for n in range(1, 8):
        for body in terms(n, 1):
            for filler in (a, b, (omega, delta), (omega, (omega, omega))):
                value = subst(body, filler)
                instances += 1
                for path, out in steps(body):
                    assert contract(value, path) == subst(out, filler)
                    edges += 1
    return instances, edges


def controls():
    assert contract(p, ()) == prefix(1, p)
    # A and Ω A may be identified, although A cannot expose two prefixes.
    for x in (a, b):
        assert all(y == x for _, y in steps(x))
    # Permitting Ω itself, P itself, or a binder breaks replay.
    assert (omega, p) == prefix(1, p)
    assert all(y == (a, p) or y == (a, (omega, p))
               for _, y in steps((a, p)))
    assert p != a
    assert contract((I, p), ()) == p
    # (λx.(λy.target) (x x)) h copies the hole and erases both copies.
    for n in range(9):
        target = prefix(n, p)
        body = ((((target,), (0, 0)),), 0)
        for hole in (a, b):
            assert contract(contract(subst(body, hole), ()), ()) == target
        # Work inside the second occurrence only before erasing.
        u = (omega, (I, I))
        t = contract(subst(body, u), ())
        assert get(t, (1, 1)) == u
        t = contract(t, (1, 1, 1))
        assert get(t, (1, 0)) == u and get(t, (1, 1)) == a
        assert contract(t, ()) == target
    # Three prefixes alone need not continue through the last argument.
    # L = λd.Ω(d K), so D L -> Ω(L L) -> Ω²(L K) -> Ω³(K K).
    k = (I,)
    left = ((omega, (0, k)),)
    assert contract((d, left), ()) == (omega, (left, left))
    assert contract((left, left), ()) == (omega, (left, k))
    assert contract((left, k), ()) == (omega, (k, k))
    assert contract((k, k), ()) == I
    # Test the nonconstant alternative under a binder at fresh z.
    for exponent in range(7):
        # A wrapper duplicates the argument but discards one copy.
        op = (((prefix(exponent, 1),), (0, 0)),)
        for period in range(1, 6):
            t = (0,)
            for _ in range(period):
                t = contract(((op, t[0]),), (0,))
                t = contract(t, (0,))
            assert t == (prefix(period*exponent, 0),)
    cells = 0
    for m in range(1, 16):
        for start in range(19):
            for width in range(24):
                end = start + width
                assert (start < start+m < end < end+m) == (width > m)
                cells += 1
    return cells


if __name__ == '__main__':
    print('hole instances and exterior steps:', check_ports())
    print('erasure, unsafe swaps, finite prefixes, shifted intervals:', controls())
