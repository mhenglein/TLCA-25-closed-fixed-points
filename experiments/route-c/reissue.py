"""Try to break the early-input schedule. These are controls, not a count."""
from itertools import product

from beta import parse, subst, steps
from check import terms

omega = parse("(λu.u u) (λu.u u)")


def blockers():
    # x can be copied, erased or put in operator position. Every step
    # after closing x with Omega must be inherited or a self-loop.
    checked = removed = 0
    for n in range(1, 9):
        for u in terms(n, 1):
            lifted = {(path, subst(v, omega)) for path, v in steps(u)}
            filled = subst(u, omega)
            closed = set(steps(filled))
            assert lifted <= closed
            for _, target in closed - lifted:
                assert target == filled
                removed += 1
            checked += 1
    identity = parse("λx.x")
    source = (0, identity)
    assert not list(steps(source))
    assert ((), identity) in steps(subst(source, identity))
    print(checked, "open terms,", removed, "extra self-loops, I fails")


def minimize(rows, penalty):
    # A pair (k,d) is a display of depth d with k choices on the
    # repeated route before it leaves. Include all inherited tails.
    return min((d-t+penalty(t), -t, k, d)
               for k, d in rows for t in range(k+1))


def shifts():
    count = 0
    for n in range(1, 7):
        for tail in product(range(1, 5), repeat=n):
            rows = [(i, i+h) for i, h in enumerate(tail)]
            p = lambda t: t//2
            low, neg, k, d = minimize(rows, p)
            assert low == min(p(i)+h for i, h in enumerate(tail))
            assert k == -neg
            # Every minimizer, including the earliest tie.
            assert all(i-t <= 1 for i, depth in rows for t in range(i+1)
                       if depth-t+p(t) == low)
            count += 1
    # Paying more than one per step defeats this test, even with no tie.
    assert minimize([(25, 26)], lambda t: 2*t)[:2] == (26, 0)
    print(count, "synthetic exit profiles, overpricing control passed")


def stream():
    # Meeting prefix, one unfiltered seed. Before fresh departures, from
    # the open earlier occurrence at t take k more continuations then read.
    for n in range(1, 121):
        values = [min(t//2+k+21+max(2*n-2*(k+t), 0)
                      for k in range(n+2)) for t in range(n+3)]
        assert min(values) == n//2+21
        # When n is even, the next price is unchanged.
        last = max(t for t, v in enumerate(values) if v == min(values))
        assert last == n + int(n % 2 == 0)
        assert values[last] == last//2 + 21 + max(2*n-2*last, 0)
        assert values[0] == n+21
    print("120 delayed stream controls, late input with immediate departure")


def exits():
    checks = 0
    for a, b, n, d in product(range(1, 6), range(6), range(10, 34), range(1, 12)):
        # Model the upper estimate with the least admissible raw minimum.
        h = n+d+5
        for u in range(-20, 21):
            debit = -u*a if u < 0 else u*b
            if debit > n+2:
                continue
            assert d+debit+2 < h
            assert h - (d+debit-1) == n+6-debit
            checks += 1
    print(checks, "checks of presence and loss thresholds")


if __name__ == "__main__":
    blockers()
    shifts()
    stream()
    exits()
