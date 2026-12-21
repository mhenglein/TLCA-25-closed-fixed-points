"""Small tests for the two assignments in §§128–131.

A witness budget is not a conversion test. Grammar checks use every
ordinary one-step successor of the visited terms, including under binders.
A missed bound would be UNKNOWN.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from cuts import D, E, I, O, app, lam, redexes
from frames import K, fire, head, normal, stats, spine
from replay import at, nodes
from self_row import A, send, tag, read_back, ski

counts = Counter()
driver = lam(2, (app(0, 1, 0), app(0, 1, 0)))


def seed(p):
    return app(driver, p, driver)


def states(p):
    # Explicit forms, independent of step().
    half = lam(1, (app(0, p, 0), app(0, p, 0)))
    assert normal(p) and normal(half) and normal(driver)
    return (seed(p), (half, driver))


tags = [lam(j, 0) for j in range(1, 8)]
atoms = {t: i for i, p in enumerate(tags) for t in states(p)}
assert len(atoms) == 2*len(tags)


@lru_cache(None)
def read(t):
    if t in atoms:
        return (atoms[t],)
    assert isinstance(t, tuple) and len(t) == 2, "unexpected root"
    return read(t[0])+read(t[1])


def grammar():
    for i, p in enumerate(tags):
        a, b = states(p)
        assert list(redexes(a)) == [(0,)]
        assert fire(a, (0,)) == b
        assert list(redexes(b)) == [()]
        assert fire(b, ()) == (a, a)
        seen = {a}
        front = {a}
        for _ in range(10):
            fresh = set()
            for t in front:
                assert set(read(t)) == {i}
                roots = [s for s in nodes(t) if at(t, s) in atoms]
                assert len(roots) == len(read(t))
                ps = list(redexes(t))
                assert len(ps) == len(roots)
                for s in ps:
                    r = fire(t, s)
                    assert set(read(r)) == {i}
                    fresh.add(r)
                    counts['grammar_edges'] += 1
            front = fresh-seen
            seen.update(front)
        counts['grammar_states'] += len(seen)


@lru_cache(None)
def patterns(n):
    # 0..2 are variables, 3..5 are literals with tags 0..2.
    # The second assignment replaces 0..2 with tags 4..6.
    if n == 1:
        return tuple(range(6))
    return tuple(t for i in range(1, n)
                 for t in product(patterns(i), patterns(n-i)))


def colors(t, offset):
    if isinstance(t, int):
        return (t+offset if t < 3 else t-3,)
    return colors(t[0], offset)+colors(t[1], offset)


def reduce_tree(t, offset):
    if isinstance(t, int):
        return seed(tags[colors(t, offset)[0]])
    return reduce_tree(t[0], offset), reduce_tree(t[1], offset)


def assignments():
    for n in range(1, 6):
        for t in patterns(n):
            left, right = colors(t, 0), colors(t, 4)
            a, b = len(set(left)) == 1, len(set(right)) == 1
            if n <= 3:
                assert read(reduce_tree(t, 0)) == left
                assert read(reduce_tree(t, 4)) == right
                counts['literal_pairs'] += 1
            assert (a and b) == (len(set(colors(t, 8))) == 1)
            counts['patterns'] += 1
            if a and b:
                counts['constant' if left == right else 'project'] += 1
            if a and not b:
                counts['first_only'] += 1


def result(t):
    # [0] is g, [1] is x. All remaining leaves are Z at the
    # second test. Keep literal applications pending except the
    # two confirmed equalities Omega X = X and Z Z = Z.
    if isinstance(t, int):
        return min(2, t)
    f, v = result(t[0]), result(t[1])
    if (f, v) in {(0, 1), (2, 2)}:
        return v
    return f, v


def updater():
    driver_o = lam(1, (O, (0, 0)))
    x = (driver_o, driver_o)
    assert head(x, 1) == (O, x)
    out = 1
    for n in range(1, 6):
        for t in patterns(n):
            assert (result(t) == 1) == (t == out)
            counts['identity'] += int(t == out)
            counts['updaters'] += 1
        out = 0, out
    # The first test alone allows z -> Z z. The second test alone
    # permits the other rule g -> Curry(g), which ignores x.
    other = seed(I)
    assert read((other, other)) == (0, 0)
    assert (other, x)[0] != O
    f = lam(1, (other, (0, 0)))
    assert head((f, f), 1) == (other, (f, f))
    assert f not in {driver, E} and (f, f) not in atoms


def examples():
    # One assignment accepts z Z0 at z=Z0. The second sees mixed tags.
    z, w = (seed(p) for p in tags[:2])
    assert head(z, 2) == (z, z)
    assert read((w, z)) == (1, 0)
    # Cancellation at a binder is invalid even if the result is fixed.
    # K I sends every argument to I. Its application to K is not K I.
    ki = (I,)
    assert head((ki, K), 1) == I and head((I, I), 1) == I
    assert normal(ki) and normal(I) and ki != I
    # An arbitrary zero need not be periodic.
    assert head(O, 1) == O and head((O, I), 1) == (O, I)
    # The initial delay cannot just be dropped at a binder.
    # Y = lambda d.d I satisfies delta Y = I but Y differs from I.
    delayed = lam(1, (0, I))
    assert normal(delayed) and delayed != I
    assert head((delayed, delayed), 3) == I
    # A proper cycle in one header. Check both steps with a second machine.
    s, t = K, ki
    swap = lam(1, app(0, t, s))
    p = tag(ski(swap))
    assert read_back(p, s) == t and read_back(p, t) == s
    assert normal(s) and normal(t) and s != t
    x = send(p, I)
    # A free head can give a good-looking header at one raw input
    # without giving it at a zero. The failure is in the first handler.
    bad = send(p, I, (I, A))
    assert fire(bad, (0, 0, 0, 1)) == x
    bad0 = send(p, I, (z, A))
    b = head((D, bad0), 3)
    root, args = spine(b)
    assert root == driver and args[:3] == [tags[0], driver, A]
    assert len(args) == 8
    # Two distinct closed terms on which open head choice matters.
    assert head((E, E), 1) == ((E, E), (E, E))
    counts['controls'] += 7


# Three alternatives at one diagonal and a genuine countercontrol.
T = lam(2, app(0, app(1, 1, 0)))
theta = T, T


def turtle(h):
    if h == theta:
        return
    assert len(h) == 1
    t = h[0]
    assert t[0] == 0
    while t[0] == 0:
        t = t[1]
    assert t[1] == 0
    turtle(t[0])


def curry(g):
    half = lam(1, (g, (0, 0)))
    return half, half


def menu_shape(t, g, is_curry):
    def guard(a):
        if g == O:
            return a == O
        try:
            return set(read(a)) == {0}
        except AssertionError:
            return False

    while guard(t[0]):
        counts['prefixes'] += 1
        t = t[1]
    if is_curry:
        for h in t:
            assert len(h) == 1 and h[0][1] == (0, 0)
            assert guard(h[0][0])
    else:
        turtle(t[0])
        assert guard(t[1])


def menus():
    for g, kind in product((O, seed(I)), (False, True)):
        initial = curry(g) if kind else (theta, g)
        front = {initial}
        seen = set(front)
        for _ in range(8):
            fresh = set()
            for t in front:
                menu_shape(t, g, kind)
                for site in redexes(t):
                    u = fire(t, site)
                    menu_shape(u, g, kind)
                    fresh.add(u)
                    counts['menu_edges'] += 1
            front = fresh-seen
            seen.update(front)
        counts['menu_states'] += len(seen)

    def saved(g, x):
        d = lam(2, (g, app(0, 1, 0)))
        return app(d, x, d)

    for g, x in ((seed(I), seed(I)), (O, O), (O, curry(O))):
        s = saved(g, x)
        assert head(s, 2) == (g, s)
        counts['saved'] += 1

    for g in (O, seed(I), K, I, curry(O)):
        assert head(curry(g), 1) == (g, curry(g))
        assert head((theta, g), 2) == (g, (theta, g))
        counts['menu_steps'] += 2


if __name__ == "__main__":
    examples()
    grammar()
    assignments()
    updater()
    menus()
    print(dict(sorted(counts.items())), dict(stats))
