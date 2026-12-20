"""Small controls for §§72–76, on Python 3.12 with no search dependencies.

Actual field and seed. The normal guarded controller selects parity for
four addresses, one ordinary choice and an identity label. No enumeration
or approval proof is implemented. No absence of conversion is inferred
from a bound. Tuples below are zero-based de Bruijn terms.
"""
from collections import Counter
from itertools import product

from cuts import I, O, app, lam
from frames import (D, K, field, head, normal, numeral, op, spine, stage,
                    stats, succ, tail)
from replay import shift

count = Counter()
other = lam(2, 0)
kappa = lam(4, app(0, 3, (3, 2), 1))
qcode = lam(2, op(1, 0))
half = lam(5, field(3, 2, app(4, 4, 3, 2, (1, kappa), (0, kappa))))
choice = lam(2, (0, app(1, 1, 0)))


def seed_parts(p, q):
    r = lam(2, app(0, shift(p, 2), shift(q, 2), 1))
    v = lam(3, (0, app(2, 2, I, shift(r, 3), qcode)))
    return v, r


def front(p, q, t):
    label = app(t, I, I)
    return app(t, I, half, half, p, q, label, label)


def selector(t):
    # R_i I = R_{i+1}; R_i sentinel gives parity of i-1.
    cont = I
    for i in reversed(range(5)):
        cont = lam(1, app(0, K, cont, K if i % 2 else other))
    return app(t, cont, lam(1, other))


def back(p, q, t):
    v, r = seed_parts(p, q)
    even = app(t, I, v, v, I, r, qcode)
    odd = app(t, I, choice, choice, op(p, q))
    return app(selector(t), lam(6, shift(even, 6)), lam(6, shift(odd, 6)),
               *(6 * [I]))


def halves():
    p, q, r, t, w, v = 5, 4, 3, 2, 1, 0
    child = app(p, p, q, r, succ(t), w, tail(p, q, r, succ(t)))
    f = lam(6, stage(p, q, r, t, front(p, q, t), (child, v)))
    p, q, r, t = 3, 2, 1, 0
    g = lam(4, (stage(p, q, r, succ(t), back(p, q, t)), tail(p, q, r, t)))
    return f, g


f, g = halves()
v, r = seed_parts(f, g)
s = app(v, v, I, r, qcode)
ordinary = app(choice, choice, op(f, g))


def call(x, y):
    return app(half, half, f, g, x, y)


def check_stops(t, target, allow_label=False):
    for _ in range(84):
        if t == target:
            return
        h, a = spine(t)
        if len(a) == 2:
            # A stop rules out D if either the first operand or the
            # operator has a different normal form or three binders.
            three = h
            for _ in range(3):
                if not isinstance(three, tuple) or len(three) != 1:
                    break
                three = three[0]
            else:
                count["two_three_binders"] += 1
                t = head(t, 1)
                continue
            assert (normal(h) and h != D) or (normal(a[0]) and a[0] != D)
            count["two_normal"] += 1
        if len(a) == 5:
            if h == half and a[0] == half:
                assert allow_label or a[-2] == a[-1]
                count["five_labels"] += 1
            else:
                assert normal(a[0]) and a[0] != half
                count["five_other"] += 1
        t = head(t, 1)
    raise AssertionError("UNKNOWN: weak head bound")


def fields():
    assert all(map(normal, [f, g, v, r, qcode, half, D, choice]))
    assert head(app(r, 0, qcode), 5) == field(f, g, 0)
    check_stops(s, field(f, g, s))
    for x, y in product([0, I, O, (O, I)], repeat=2):
        w = call(x, y)
        nxt = field(f, g, call((x, kappa), (y, kappa)))
        check_stops(w, nxt, True)
        count["open_calls"] += 1
    t = numeral(0)
    for i in range(4):
        choices = [t] if i == 0 else [t, numeral(i)]
        for u in choices:
            e = app(u, I, I)
            check_stops(front(f, g, u), field(f, g, call((e, kappa), (e, kappa))))
            x = ordinary if i % 2 else s
            check_stops(back(f, g, u), field(f, g, x))
            count["addresses"] += 1
        t = succ(t)
    # Confirm the actual two circuits insert exactly these print sources.
    h = stage(f, g, 0, numeral(0), I)
    t = numeral(0)
    assert head(h, 6) == stage(f, g, 0, t, front(f, g, t),
                                (stage(f, g, 0, succ(t), I), tail(f, g, 0, t)))
    assert head(tail(f, g, 0, t), 4) == (stage(f, g, 0, succ(t), back(f, g, t)),
                                         tail(f, g, 0, t))


def pack(*args):
    return lam(1, app(0, *(shift(x, 1) for x in args)))


def dynamics():
    # Update the state inside a three-field encoding, keeping the label.
    update = lam(1, (0, lam(4, pack(3, 2, 1, pack(2, 0)))))
    half_stream = lam(2, pack(0, app(1, 1, 0)))
    for a, b, c in product([0, I, O], repeat=3):
        assert head(app(pack(a, b, c), kappa), 4) == pack(a, (a, b), c)
        start = app(half_stream, half_stream, (a, b))
        assert head(start, 2) == pack((a, b), start)
        z = pack(a, b, c, start)
        for _ in range(5):
            advance = head(app(update, z), 6)
            stored = spine(z[0])[1][-1]
            assert advance == pack(a, b, c, pack(b, start))
            assert stored == shift(start, 1)
            z = advance
            start = pack(b, start)
            count["updates"] += 1


def finite_controls():
    # Exact finite maps test the synchronization issue, not beta equality.
    for gmap in product(range(4), repeat=4):
        for x in range(4):
            seen = []
            t = x
            while t not in seen:
                seen.append(t)
                t = gmap[t]
            fixed = (x == gmap[x])
            if not fixed and seen[-1] == t:
                count["bad_direct_codes"] += 1
            # Finite exception list followed by the constant tail G x.
            def state(n):
                return (gmap, x, () if fixed else (x,) * n, gmap[x])
            for n in range(5):
                for m in range(1, 6):
                    assert (state(n) == state(n + m)) == fixed
                    count["period_tests"] += 1
    assert count["bad_direct_codes"] > 0
    for m in range(1, 13):
        t = tuple(range(m))
        visits = [(t[i:] + t[:i]) for i in range(m)]
        assert len(set(visits)) == m
        count["rotations"] += 1


if __name__ == "__main__":
    fields()
    dynamics()
    finite_controls()
    print("beta", stats["beta_steps"])
    print(dict(sorted(count.items())))
