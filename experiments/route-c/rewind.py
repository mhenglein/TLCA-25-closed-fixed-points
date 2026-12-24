"""Positive and failure controls for the period test in route-c-rewind.md."""
from math import lcm
from beta import lam, parse, steps
from inert import apply, head_steps
from menu import cell, fields
from predecessor import I, K, fire, head, numeral, omega

# Positive Scott index 1, and a normal stand-in print t on both sides.
index = r"(\b c.c (\x y.x))"
zero = parse(index)
f = parse(r"\p q a t w v.p p q a t (a t) "
          r"((p p q a (\b c.c t) w (q p q a (\b c.c t))) v)")
g = parse(r"\p q a t.p p q a (\b c.c t) (a t) "
          r"(q p q a (\b c.c t)) (q p q a t)")


def field(p, q, payload):
    # The receiver is bound at index zero. All inserted expressions are closed.
    return (apply(p, p, q, 0, zero, (0, payload), apply(q, p, q, 0, zero)),)


def terminal(m):
    ts = [f"t{i}" for i in range(m)]
    rotate = " ".join(ts[1:] + ts[:1])
    half = parse("\\r p q " + " ".join(ts) + r" h.h (t0 (\x y.x) (\x.x)) "
                 + r"(\a.p p q a " + index + " (a (r r p q " + rotate
                 + ")) (q p q a " + index + "))")
    assert not list(steps(half))
    base = [cell(I, K), cell(K, I)]
    packets = [cell((base[i % 2],), numeral(i)) for i in range(m)]
    assert all(not list(steps(t)) for t in packets)
    current = apply(half, half, f, g, *packets)
    first = current
    for i in range(m):
        assert [p for p, _ in steps(current)] == [(0,) * (m + 2)]
        t = current
        for arity in range(m+3, 0, -1):
            op, args = head(t)
            assert lam(op) and len(args) == arity
            assert args[-1] == packets[-1]
            t = fire(t)
        left, right = fields(t)
        assert head_steps(left, 4) == base[i % 2]
        packets = packets[1:] + packets[:1]
        current = apply(half, half, f, g, *packets)
        assert right == field(f, g, current)
        assert (current == first) == (i+1 == m)
    return m


def mask():
    checked = 0
    for r in [I, K, omega, parse(r"\x.x x"), parse(r"\x y.y")]:
        t = fire((field(f, g, omega), r))
        for j in range(24):
            op, args = head(t)
            assert lam(op) and len(args) == 6 - j % 6
            if len(args) == 6:
                assert args[2] == r and args[3] == zero
            elif len(args) == 4:
                assert args[1] == zero != g
            t = fire(t)
            checked += 1
    return checked


def periods():
    # Simulate clean cycles N, with H sending i to i-1. A bounded menu of
    # shifts always misses large N, but can cover any prescribed finite set.
    tests = 0
    for m in range(2, 102, 2):
        for shift in range(151):
            hit = (-shift) % m == 1
            assert hit == ((shift + 1) % m == 0)
            assert not hit or m <= shift + 1
            tests += 1
    for bound in range(2, 30, 2):
        common = lcm(*range(2, bound+1, 2))
        assert all((1-common) % m == 1 for m in range(2, bound+1, 2))
    # Dropping the distinguishing normal packet index leaves only two phases.
    for m in range(4, 32, 2):
        weak = tuple(i % 2 for i in range(m))
        assert weak[2:] + weak[:2] == weak
    return tests


def axes():
    tests = 0
    for m in range(4, 82, 2):
        a, b = 2, 0
        shifts = [tuple((i-j) % m for i in range(m)) for j in range(m)]
        assert any(s[b] == a and s[a] == b for s in shifts) == (m == 4)
        if m == 4:
            continue
        assert shifts[m-2][b] == a and shifts[m-2][a] not in (a, b)
        rows = [(b, b), (b, a), (a, b)]
        for k in (0, 1):
            for s in shifts:
                assert [s[row[k]] for row in rows] != [b, a, a]
                tests += 1
    return tests


if __name__ == "__main__":
    print(sum(terminal(m) for m in (2, 4, 6, 8)), "terminal openings")
    print(mask(), "stage stops with five receivers")
    print(periods(), "shift tests, bounded-period and untagged controls")
    print(axes(), "two-input shifts, swap and constant-history controls")
