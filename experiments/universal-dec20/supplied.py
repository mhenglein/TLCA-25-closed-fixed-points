"""Closed reductions for supplied operands and failed state lifting.

Only positive witnesses. These are finite controls for §§140–143.
A missed budget would be UNKNOWN. No inference from a divergent run.
"""
from collections import Counter

from cuts import I, D, O, app, lam
from frames import K, J, fire, head, stats

counts = Counter()


def selector(n, j):
    """Choose input j with indices starting at one."""
    assert 1 <= j <= n
    return lam(n, n-j)


def choice(k, b, a):
    # Apply z to an arbitrary tuple and then to C or to z itself.
    args = [I]*k
    t = selector(k+5, k+2)
    c = selector(k+3, k+3)
    z = lam(k+1, app(0, *args, t, a, b))
    h = selector(3, 2)
    probe = lam(k+2, h)
    p = lam(1, app(0, *args, probe, I, z, c))

    # A concrete D_p. The first transition can copy a driver in an
    # uninspected field. The head resolutions below do not use it.
    l = [app(0, i, 0) for i in range(k, 0, -1)]
    r = list(range(k, 0, -1))
    arm = lam(k+1, (app(0, *l, (p, 0)), app(0, *r, 0)))
    assert head((p, arm), 1+(k+1)+(k+2)+3) == z
    assert head((p, z), 1+(k+1)+(k+2)+3+1) == c
    junk = [O]*k
    assert head(app(z, *junk, c), k+1+k+3) == b
    assert head(app(z, *junk, z), 2*(k+1)+k+5) == a
    counts['selectors'] += 1
    return p, z, c


def path(k, b, a, p, z, c):
    # A full answer with both transitions equal to the identity.
    data = list(range(k, 0, -1))
    code = lam(k+1, (app(0, *data, (p, 0)), app(0, *data, 0)))
    s = [D, O, K, I, J][:k]
    x = app(code, *s, code)
    y = head(x, k+1)
    assert y == (app(code, *s, (p, code)), x)
    y = head(y, k+1, (0,))
    a0 = k+1 + 1 + k+2 + 3
    y = head(y, a0, (0, 0, 1, 1))
    y = head(y, a0+1, (0, 0, 1))
    y = head(y, a0, (0, 0, 0)+(0,)*k)
    assert y == ((app(z, *s, c), app((p, code), *s, (p, code))), x)
    y = head(y, k+1+k+3, (0, 0))
    y = head(y, a0, (0, 1)+(0,)*(k+1))
    y = head(y, a0, (0, 1, 1))
    y = head(y, 2*(k+1)+k+5, (0, 1))
    assert y == app(b, a, x)
    counts['answers'] += 1


def active_argument():
    # The ordinary parameter placement p cannot recover the old seed
    # by a uniform section. A different placement leaves the update fixed.
    top = (0, 0)
    d = lam(1, (top, top))
    z = d, d
    j = lam(2, z)
    r = app(0, 1, j, z, 1)
    plain = lam(2, (app(0, 1, 0), app(0, r, 0)))
    for p in (I, O, lam(5, I), K):
        left = app(0, 1, 0)
        right = app(0, r, 0)
        u = lam(2, app(p, left, right))
        v = lam(2, (app(0, 1, (p, 0)), right))
        if p == I:
            assert fire(u, (0, 0, 0)) == plain
            assert fire(v, (0, 0, 0, 1)) == plain
        for s in (z, K, O):
            first = head(app(u, s, j, z, s), 2)
            first = head(first, 2, (0, 0, 0, 1))
            first = head(first, 2, (0, 0, 1))
            assert first == app(p, z, z, z, s)
            second = head(app(v, s, j, z, s), 2+2)
            second = head(second, 2, (0, 0, 1))
            assert second == app(z, z, z, s)
            assert fire(fire((z, s), (0,)), (0, 0)) == second
            counts['updates'] += 1
        answer = app(v, z, v)
        g = app(v, z, (p, v))
        y = head(answer, 2)
        assert y == (g, app(v, app(v, z, j, z, z), v))
        y = head(y, 4, (1, 0, 1))
        y = head(y, 2, (1, 0, 1, 0, 0, 1))
        assert y == (g, app(v, app(z, z, z, z), v))
        t = g, answer
        # Common reduct with the proposed fixed point equation.
        for i in range(3):
            t = fire(t, (1, 0, 1)+(0,)*i)
        assert t == y
        counts['alternative'] += 1
        if p == lam(5, I):
            assert head(g, 2+4) == lam(1, I)
            assert head((g, answer), 2+5) == I


def requests():
    # h free-head operands, s outside arguments, m guaranteed binders
    # at the filled head. A divergent opening retains the last three.
    for k in range(25):
        cases = [(k+2, 0, k+1), (k+2, 1, k+1), (0, k+3, k+1)]
        cases += [(0, k+2-i, k+1-i) for i in range(k+1)]
        cases += [(k+1, 0, k+1), (0, k+2, k+1)]*2
        cases.append((0, k+3, k+1))
        for h, s, m in cases:
            assert h+s-3 < m
            counts['widths'] += 1
        assert k+4-3 == k+1  # earlier test of B loses the binder
        assert k+3-2 == k+1  # one external operand too few
        counts['boundaries'] += 2


if __name__ == "__main__":
    for width in range(6):
        for b0, a0 in ((O, I), (K, O), (I, J)):
            vals = choice(width, b0, a0)
            path(width, b0, a0, *vals)
    active_argument()
    requests()
    print(dict(sorted(counts.items())), dict(stats))
