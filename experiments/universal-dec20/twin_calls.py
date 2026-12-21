"""Finite controls for §§136–139. These tests do not decide conversion.

The first part uses finite transition tables. The second part checks
ordinary contractions, including failed local matches on actual fixed
answers. Hitting a search cap would be UNKNOWN.
"""
from collections import Counter
from itertools import product

from cuts import I, O, app, lam
from frames import K, fire, head, spine, stats
from stage_control import power

counts = Counter()


def quotient(left, right):
    # Equate two inputs if all words at some common depth have equal
    # outputs. This is the increasing relation starting at equality.
    c = tuple(range(len(left)))
    for _ in range(len(left)+1):
        seen = {}
        new = tuple(seen.setdefault((c[i], c[j]), s)
                    for s, (i, j) in enumerate(zip(left, right)))
        if c == new:
            return c
        c = new
    raise AssertionError("closure budget exhausted, UNKNOWN")


def turns(f, i, m):
    for _ in range(m):
        i = f[i]
    return i


def orbit(f, i):
    seq = []
    while i not in seq:
        seq.append(i)
        i = f[i]
    return seq[seq.index(i):]


def check_table(left, right):
    # Count matching returns on classes directly, then on raw states.
    c = quotient(left, right)
    n = len(left)
    for g in set(c):
        for m in range(1, 2*n+1):
            direct = set()
            genuine = {}
            for i in set(c):
                s = i
                for _ in range(m):
                    if c[left[s]] != g:
                        break
                    s = c[right[s]]
                else:
                    if s == i:
                        direct.add(i)
            for i in range(n):
                cycle = orbit(right, i)
                if i not in cycle or m % len(cycle):
                    if c[i] in direct:
                        counts['transient_spellings'] += 1
                    continue
                if all(c[left[a]] == g for a in cycle):
                    assert c[i] not in genuine
                    genuine[c[i]] = i
            assert direct == set(genuine)
            counts['class_returns'] += len(direct)
            counts['class_tests'] += 1
    counts['graphs'] += 1


def one_block(right):
    n = len(right)
    per = {i for i in range(n) if i in orbit(right, i)}
    q = n
    tag = {i: n+1+j for j, i in enumerate(sorted(set(range(n))-per))}
    size = n+1+len(tag)
    update = right+tuple(range(n, size))
    left = tuple(tag.get(i, q) for i in range(size))
    c = quotient(left, update)
    assert c == tuple(range(size))
    for i in range(n):
        for m in range(1, 2*n+1):
            # Read every left child first. Stop at the first wrong one.
            s = i
            match = True
            for _ in range(m):
                if left[s] != q:
                    match = False
                    break
                s = update[s]
            assert (match and s == i) == (turns(right, i, m) == i)
            counts['block_tests'] += 1
    counts['blocks'] += 1


def graphs():
    for n in range(1, 5):
        opts = tuple(product(range(n), repeat=n))
        for r in opts:
            one_block(r)
            if n <= 3:
                for l in opts:
                    check_table(l, r)
    assert quotient((0, 0), (0, 0)) == (0, 0)   # transient lost
    assert quotient((0, 1), (0, 1)) == (0, 1)   # second left side wrong
    assert counts['transient_spellings'] > 0


def circuits():
    # State 0 is the anchor. Inputs 1,2,3 form a cycle. The incoming
    # transient 4 carries the separate tag 5, itself a fixed state.
    left = (0, 0, 0, 0, 5, 0)
    right = (0, 2, 3, 1, 0, 5)
    n = len(left)
    tag = [lam(n, n-1-j) for j in range(n)]

    def part(side):
        return app(0, app(1, *(tag[i] for i in side)), 0)

    def call(i, d):
        return app(d, tag[i], d)

    def driver(p=None):
        a, b = part(left), part(right)
        return lam(2, (a, b) if p is None else app(p, a, b))

    d = driver()
    assert fire(driver(I), (0, 0, 0)) == d
    for p in (None, O, (O,), lam(2, I)):
        h = driver(p)
        for i in range(n):
            t = head(call(i, h), 2)
            t = head(t, n, (0, 1, 0, 1) if p else (0, 0, 1))
            t = head(t, n, (1, 0, 1))
            a = call(left[i], h)
            b = call(right[i], h)
            assert t == ((p, a) if p else a, b)
            counts['forks'] += 1
    erased = fire(driver((O,)), (0, 0, 0))
    assert erased == lam(2, (O, part(right)))
    z = call(0, d)
    for i in range(n):
        t, s, a = call(i, d), i, ()
        for m in range(1, 7):
            t = head(t, 2, a)
            t = head(t, n, a+(0, 0, 1))
            t = head(t, n, a+(1, 0, 1))
            s = right[s]
            a += (1,)
            expected = power(z, call(i, d), m)
            if i == 4:
                assert t == (call(5, d), power(z, z, m-1))
            # This is equality of displayed syntax, not a negative
            # beta test. Separation uses the argument in (404).
            assert (t == expected) == (s == i)
            counts['paths'] += 1
    assert right[1] == 2 and right[right[1]] == 3


def arm(half):
    """Read the four rigid slots for the width-zero local tests only.

    Each test has the displayed literal spine up to the indicated
    mismatch. General open head recognition uses (408) instead.
    """
    top, args = spine(half[0])
    if top != 0 or len(args) != 2 or args[0] != 0:
        return 'left'
    terminal, tail = spine(args[1])
    if terminal != 0 or len(tail) != 1:
        return 'right'
    return 'ready' if tail[0] == 0 else 'saved'


def installation():
    # l(t,d)=t, r(t,d)=d. The original solution uses the actual driver
    # as anchor. Changing the driver and keeping the anchor fails.
    def half(p=None):
        a, b = app(0, 1, 0), app(0, 0, 0)
        return lam(2, (a, b) if p is None else app(p, a, b))

    d = half()
    h = half(O)
    assert fire(half(I), (0, 0, 0)) == d
    z = app(d, d, d)
    assert head(z, 2) == (z, z)
    y, w = app(h, d, h), app(h, h, h)
    assert head(y, 2) == app(O, y, w)
    assert head(w, 2) == app(O, w, w)
    # Pending calls retain their left input and the two driver heads
    # differ. The mathematical separation is by the left branch.
    assert spine(d[0][0])[0] == 0
    assert h[0][0][0][0] == O
    assert head(y, 1)[0][0][0][1][0][1] == d
    assert head(w, 1)[0][0][0][1][0][1] == h
    counts['anchor_control'] += 1


def slots():
    # Width zero. All syntactic head requests before the stated failure
    # match. Complete each whole redex to the indicated self-idempotent.
    dd = (0, 0)
    d = lam(1, (dd, dd))
    z = d, d
    assert arm(d) == 'ready'
    assert fire(z, ()) == (z, z)

    # W a closed zero. Exposure of two extra operands witnesses (409).
    m = lam(1, (dd, z))
    y = fire((m, d), ())
    assert y == (z, z)
    assert fire(fire(z, ()), (0,)) == app(z, z, z)
    assert arm(m) == 'right'
    counts['bad_W'] += 1

    # J a closed zero even though the W head matches.
    m = lam(1, (dd, (0, z)))
    y = fire((m, d), ())
    assert y == (z, (d, z))
    u = fire(y, (1,))
    assert u == (z, ((z, z), (z, z)))
    assert arm(m) == 'saved'
    assert fire(fire(fire(fire(z, ()), (1,)), (1, 0)), (1, 1)) == u
    counts['bad_J'] += 1

    # C a closed zero. c -> q q and q q -> (q q) c.
    half = lam(1, (dd, (1, 1)))
    w = lam(1, (half, half))
    c = w, w
    q = lam(1, (dd, c))
    v = q, q
    assert fire(c, ()) == v
    assert fire(v, ()) == (v, c)
    assert fire((v, c), (1,)) == (v, v)
    assert fire((d, q), ()) == (v, v)
    assert arm(q) == 'right'
    counts['bad_C'] += 1

    # J' a closed term reaching a binder in place of the bare driver.
    w = lam(2, (dd, (0, (1, 1))))
    q = w, w
    assert fire(q, ()) == lam(1, (dd, (0, q)))
    v = q, q
    assert head(v, 2) == (v, v)
    assert fire((d, q), ()) == (v, v)
    assert arm(fire(q, ())) == 'saved'
    counts['bad_saved_C'] += 1

    # J a literal binder equal to the driver after filling only.
    m = lam(1, (dd, (0, d)))
    assert fire((m, d), ()) == (z, z)
    assert arm(m) == 'saved'
    counts['bad_saved_W'] += 1


if __name__ == "__main__":
    graphs()
    circuits()
    slots()
    installation()
    print(dict(sorted(counts.items())), dict(stats))
