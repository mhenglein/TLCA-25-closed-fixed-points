"""Finite beta witnesses for sections 23 and 24, plus failing controls.

All indices are nonnegative. Free variables use ordinary shifted indices.
Each contraction is replayed with the repository's separate named checker.
The raw print here is a guarded constant, not a complete proof enumerator.
"""
from collections import Counter
from itertools import product

from cuts import O, I, lam, app, named_step, redexes
from replay import step, at, nodes, shift

stats = Counter()
J, K, C = lam(2, (1, 0)), lam(2, 1), lam(3, ((2, 0), (1, 0)))
D = lam(2, app(0, J, I, I, I, app(0, J, C, K, I, 1, app(1, 1, 0))))
t0 = (app(0, I),)
kI = (I,)


def fire(t, p):
    target = step(t, p)
    assert named_step(t, p) == target
    stats["beta_steps"] += 1
    return target


def spine(t):
    args = []
    while isinstance(t, tuple) and len(t) == 2:
        args.append(t[1])
        t = t[0]
    return t, args[::-1]


def head(t, count, pos=()):
    for _ in range(count):
        root, args = spine(at(t, pos))
        assert args and isinstance(root, tuple) and len(root) == 1
        t = fire(t, pos + (0,)*(len(args)-1))
    return t


def weak_target(t, target, limit):
    for _ in range(limit):
        if t == target:
            return
        t = head(t, 1)
    raise AssertionError("head budget exhausted, UNKNOWN")


def normal(t):
    return next(redexes(t), None) is None


def normalize(t, limit):
    for _ in range(limit):
        p = next(redexes(t), None)
        if p is None:
            return t
        t = fire(t, p)
    raise AssertionError("normalization budget exhausted, UNKNOWN")


def numeral(k):
    return (app(0, *((I,)*(k+1))),)


def succ(t):
    return (app(shift(t, 1), 0, I),)


def tail(p, q, r, t):
    return app(q, p, q, r, t)


def stage(p, q, r, t, x, v=None):
    return app(p, p, q, r, t, (r, x), tail(p, q, r, t) if v is None else v)


def field(p, q, x, m=1):
    for _ in range(m):
        x = (app(0, D, stage(shift(p, 1), shift(q, 1), 0, t0, shift(x, 1))),)
    return x


def op(p, q):
    return (field(shift(p, 1), shift(q, 1), 0),)


def printer(p, q, t):
    # E(t) = t I (lambda f.K). A literal operator is installed to the right.
    return app(t, I, (K,), op(p, q))


def halves():
    p, q, r, t, w, v = 5, 4, 3, 2, 1, 0
    child = app(p, p, q, r, succ(t), w, tail(p, q, r, succ(t)))
    front = stage(p, q, r, t, printer(p, q, t), (child, v))
    p, q, r, t = 3, 2, 1, 0
    back = app(stage(p, q, r, succ(t), printer(p, q, t)), tail(p, q, r, t))
    return lam(6, front), lam(4, back)


f, g = halves()


def check_stages():
    assert all(map(normal, (D, f, g, op(0, 1))))
    assert not normal(op(f, g))
    for j in range(9):
        t = numeral(j)
        assert normalize(succ(t), 8) == numeral(j+1)
        assert normalize(app(t, I), 24) == I
        assert normalize(printer(f, g, t), 24) == K
        assert printer(f, g, t)[1] == op(f, g)
        # Deleting the I at the guard does not generally preserve this result.
        if normalize(app(t, (K,), I), 30) != K:
            stats["bad_guard"] += 1
        stats["indices"] += 1

    for r in (0, I, O, (O, O), lam(1, (0, 1))):
        for x in (1, I, O):
            seed = stage(f, g, r, t0, x)
            h = seed
            for j in range(18):
                root, args = spine(h)
                assert len(args) == 6-j % 6 and len(root) == 1
                if len(args) == 6:
                    assert root == f and args[:4] == [f, g, r, t0]
                    if j == 0:
                        assert h != stage(f, g, r, numeral(1), x)
                    stats["six_stops"] += 1
                if len(args) == 4:
                    assert args[1] == t0 and args[1] != g
                    stats["four_stops"] += 1
                if len(args) == 1:
                    # The right operand at a one-argument stop cannot be
                    # the normal right half of Omega. Check the two tail forms.
                    right = args[0]
                    if j == 5:
                        assert right == tail(f, g, r, t0)
                        right = head(right, 4)
                    assert spine(right[0])[0] == f and len(spine(right[0])[1]) == 6
                    stats["one_stops"] += 1
                h = head(h, 1)
            # The same payload occurs at one child after a front expansion.
            old = (r, x)
            child = stage(f, g, r, succ(t0), x)
            front = head(seed, 6)
            assert front == stage(f, g, r, t0, printer(f, g, t0),
                                  (child, tail(f, g, r, t0)))
            assert spine(child)[1][-2] == old
            back = head(tail(f, g, r, t0), 4)
            assert back == (stage(f, g, r, succ(t0), printer(f, g, t0)),
                            tail(f, g, r, t0))
            stats["front_back"] += 1

    # Without the explicit R arguments an entire wrapper can be forged.
    # R' = lambda u.r I makes the wrapper R' Omega reduce to r I.
    fake = (app(1, I),)
    no_r = lambda r, x: app(f, f, g, t0, (r, x), app(g, f, g, t0))
    assert fire(no_r(fake, O), (0, 1)) == no_r(0, I)
    assert normal(fake) and fake != 0 and normal(0)
    assert spine(stage(f, g, fake, t0, O))[1][2] != 0


def check_axes():
    def resolve(h, slot):
        # Normalize only the raw slot and the two new index arguments.
        root = (0, 1)
        pos = root+slot+(0, 1, 1)
        assert at(h, pos) == printer(f, g, t0)
        h = head(h, 4, pos)
        for rel in ((1, 0, 0, 0, 1), (1, 0, 1, 1)):
            assert at(h, root+rel) == succ(t0)
            h = fire(h, root+rel+(0, 0))
        return h

    probe = (app(0, D, app(O, 0)),)
    assert list(redexes(probe)) == [(0, 1, 0)]
    assert fire(probe, (0, 1, 0)) == probe
    for z in (0, I, O, (O, I), ((0, 1),), probe):
        # M(x,K) comes from expanding the back of B[x], M(K,x) the front.
        x = shift(z, 1)
        nxt = numeral(1)
        v = tail(f, g, 0, t0)
        for use_front in (False, True):
            a, b = (K, x) if use_front else (x, K)
            expected = (app(0, D, stage(f, g, 0, t0, a, (stage(f, g, 0, nxt, b), v))),)
            h = field(f, g, z)
            if use_front:
                h = resolve(head(h, 6, (0, 1)), ())
            else:
                h = resolve(head(h, 4, (0, 1, 1)), (1, 0))
            assert h == expected
            stats["axes"] += 1


def operator(a):
    q = shift(a, 1)
    return (app(q, J, I, I, I, app(q, J, C, K, I, D, 0)),)


def code(r):
    # Church tree application, C, K, I are the four bound variables.
    def tree(t):
        if isinstance(t, int):
            return t
        return app(3, tree(t[0]), tree(t[1]))
    return lam(4, tree(app(2, 0, 0, 0, app(1, 0, 0), r)))


def check_controller():
    q0 = lam(4, kI)
    for q in (0, I, O, (O, O), q0, code(1), code(app(1, 0))):
        x = app(D, D, q)
        assert head(x, 2) == head(app(operator(q), x), 1)
        stats["moving_pairs"] += 1
    assert normalize(operator(q0), 20) == kI
    weak_target(app(D, D, q0), I, 20)

    for tree, answer in ((1, D), (app(1, 0), None), (app(1, app(1, 0)), I)):
        q = code(tree)
        assert normal(q)
        x = app(D, D, q)
        assert list(redexes(x)) == [(0,)]
        after = head(x, 1)
        calls = [p for p in nodes(after) if at(after, p) == (D, D)]
        assert len(calls) == 1 and calls[0][:2] == (0, 0)
        after = head(after, 1)
        assert at(after, (1, 0, 1)) == D and at(after, (1, 1)) == x
        weak_target(after, x if answer is None else answer, 180)
        stats["toy_codes"] += 1


def check_returns():
    first = None
    sizes = []
    for m in range(1, 6):
        a = lam(4, field(2, 1, app(3, 3, 2, 1, 0), m))
        assert normal(a)
        sizes.append(sum(1 for _ in nodes(a)))
        for p, q in ((f, g), (0, 1), (O, I), (lam(6, I), g)):
            for y in (2, I, O, (O, O), ((0, 1),)):
                w = app(a, a, p, q, y)
                h = w
                for j in range(4, 0, -1):
                    root, args = spine(h)
                    assert len(root) == 1 and len(args) == j and args[-1] == y
                    if j == 2 and q == g:
                        assert args[0] == g and normal(g) and g != D
                    h = head(h, 1)
                assert h == field(p, q, w, m)
                if p == f:
                    assert list(redexes(w)) == [(0, 0, 0)]+[(1,)+s for s in redexes(y)]
                    # Compare to a forward display after changing only the label.
                    if y == O:
                        assert fire(w, (1,)) == w
                    if y == I and first is None:
                        first = w
                    if m > 1:
                        assert first != w and a != spine(first)[0]
                if p == lam(6, I):
                    assert head(h, 6, (0, 1)) == (app(0, D, I),)
                    stats["constant_specializations"] += 1
                stats["four_step_returns"] += 1
    assert sizes == sorted(set(sizes))
    print("half_sizes", sizes)


def mixed_logic():
    # Finite implication test independent of beta reduction. A proposed
    # auxiliary solution Y already has its own frame flag by Y = L(X,Y).
    for fy, ds, fp, hit in product((False, True), repeat=4):
        hypotheses = {
            "inside": not hit or fp,
            "move": not fp or fy,
            "retain": ds,
            "split": not (fy and ds and hit),
        }
        fails = [k for k, v in hypotheses.items() if not v]
        if not fails:
            assert not hit
        if hit and len(fails) == 1:
            stats["without_" + fails[0]] += 1
        stats["logical_rows"] += 1
    assert all(stats["without_" + k] for k in hypotheses)


def main():
    check_stages()
    check_axes()
    check_controller()
    check_returns()
    mixed_logic()
    assert stats["bad_guard"] == stats["indices"]
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
