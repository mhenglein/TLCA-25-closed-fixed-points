"""Checks for the delayed comparison in sections 86-88.

Use finite first-coordinate cycles, not a lambda model for the classifier.
The separate beta tests keep that classifier as a free symbol. A timeout in
a bounded computation is UNKNOWN.
"""
from collections import Counter
from itertools import combinations_with_replacement, product

from field_cycle import pack
from slot_states import abs_on
from zero_power import I, K, O, app, beta, fill, lam, normal, power, spine, stats

results = Counter()


def witness(t, i, j):
    # A fictitious stalled stage t is after both compared levels.
    assert max(i, j) < t
    return t - i, t - j


def stage(t, size, defect=None):
    # A phase a moves forward to a+1. Frozen endpoints carry a zero as
    # second coordinate. A continued stage has a binder there instead.
    def frozen(a, k, u, v):
        if defect == "hide_period":
            k = 0
        if defect == "hide_first":
            u = v
        return a, ("zero", k, u, v)

    def forward(z):
        a, state = z
        anchor = state == ("hit",)
        if state[0] == "zero" and state[2] == state[3]:
            anchor = True
        if defect == "overlap":
            anchor = True
        tag = ("hit",) if anchor else ("box", z)
        return (a+1) % size, tag

    layers = {}
    for i in reversed(range(t+1)):
        for a, k, u, v in product(range(size), (size-1, 2*size-1), range(2), range(2)):
            key = (i, a, k, u, v)
            if i == t:
                layers[key] = frozen(a, k, u, v)
            else:
                old = layers[(i+1, (a+k) % size, k, u, v)]
                layers[key] = forward(old)
    mismatch = 0
    active = [row for row in layers if row[0] < t]
    for left, right in combinations_with_replacement(active, 2):
        i, a, k, u, v = left
        j, b, l, w, x = right
        n, m = witness(t, i, j)
        expected = a == b and ((u == v and w == x) or (i, k, u, v) == (j, l, w, x))
        actual = layers[left] == layers[right]
        mismatch += actual != expected
        if defect is None:
            results["comparisons"] += 1
            results["different_periods"] += k != l
            results["positive"] += actual
            if n != m and actual:
                assert u == v and w == x
                results["unequal_levels"] += 1
    if defect is None:
        assert mismatch == 0
        # A failed wait still has a separate diagonal code at its own
        # level. Taking an earlier comparison of those codes is invalid.
        for a in range(size):
            l = layers[t, a, size-1, 0, 0]
            r = layers[t, a, 2*size-1, 1, 1]
            assert l != r and forward(l) == forward(r)
            results["missed_early_equalities"] += 1
    else:
        results[defect] += mismatch


def syntax():
    # The occurrence of the first label is under the box. A stop must
    # instead preserve both labels as literal final arguments of a zero.
    f, a, k, u, v, z, w, c = range(-1, -9, -1)
    pred = app(k, f, a)
    entry = pack(pred, app(w, f, pred, k, u, v))
    ret = abs_on([f, a, k, u, v], pack(app(c, f, entry)))
    op = abs_on([z], pack(app(f, app(z, K)), pack(app(c, f, z))))
    for d in range(6):
        num = lam(2, power(1, d, 0))
        for left, right in ((u, v), (I, K), (I, I)):
            state = pack(a, app(ret, f, a, num, left, right))
            old = fill(fill(fill(entry, k, num), u, left), v, right)
            y = normal(app(op, old))
            assert normal(state) == pack(a, pack(app(c, f, normal(old))))
            assert y == pack(power(f, d+1, a), pack(app(c, f, normal(old))))
            results["programs"] += 1
        # The open comparison needs f^(d+1) a = a, tested here at I.
        rooted = fill(old, f, I)
        assert normal(app(fill(op, f, I), rooted)) == normal(fill(state, f, I))
        results["fixed"] += 1
        for left, right in product([I, K, O], repeat=2):
            term = app(O, f, a, num, left, right)
            h, args = spine(term)
            assert h == O[0] and args[-2:] == [left, right]
            assert beta(term, (0,)*5) == term
            results["zero_calls"] += 1


if __name__ == "__main__":
    syntax()
    for t, size, defect in product(range(1, 6), range(1, 5),
                                   (None, "hide_period", "hide_first", "overlap")):
        stage(t, size, defect)
    assert all(results[d] for d in ("hide_period", "hide_first", "overlap"))
    print(dict(sorted(results.items())), dict(stats))
