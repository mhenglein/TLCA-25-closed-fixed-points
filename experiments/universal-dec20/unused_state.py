"""Checks for §§115–116. Compare actual runs, marked expansions and periods.

Unshared visits and inverses use cuts.py, with a second direct machine for
the I vs W = Ω I test. Only finite prefixes of executions are tested.
"""
from collections import Counter
from itertools import product

from cuts import I, O, app, lam, expand, at, nodes, change, path, visits


stats = Counter()


def rep(c, f, x):
    for _ in range(c):
        x = app(f, x)
    return x


def build(r, x, f, c, e):
    d = lam(2, rep(c, f, app(1, rep(e, f, 1), app(r, 0))))
    return app(d, d, x)


def sequence(t, n, marked=()):
    seen = []
    rows = []
    labels = 0
    for event in visits(t, 20000):
        if event.pos in marked:
            assert event.kind == "pop"
            labels += 1
        seen.append(event.pos)
        if event.kind == "push" and event.height == 0:
            start = len(seen), labels
        if event.kind == "pop" and event.height == 1:
            i, s = start
            rows.append((i, s, len(seen)-i+1))
            if len(rows) == n:
                return seen, rows
    raise AssertionError("UNKNOWN prefix")


def density(c, e, r, x):
    # e wraps the saved d with extra I calls. With e > 0 this is only
    # an affine-count control, with no productivity hypothesis.
    free = build(r, x, -1, c, e)
    marks = {p for p in nodes(free) if at(free, p) == -1}
    t = build(r, x, I, c, e)
    u = build(r, x, I, 0, 0)
    ps = []
    for site in ((0, 0, 0, 0), (0, 1, 0, 0)):
        ps += [site]*c + [site+(0, 1)]*e
    v, b = path(t, ps)
    assert v == u
    canonical, rounds = sequence(u, 19)
    actual, rows = sequence(t, 19*(1+c))
    expanded = expand(b, canonical)
    assert actual[:len(expanded)] == expanded[:len(actual)]
    # Check the exact surviving endpoints and counts, not just sums.
    counts = []
    for j, (pos, _, length) in enumerate(rounds):
        assert length == j+4
        p = len(expand(b, canonical[:pos]))
        assert actual[p-1] == b[canonical[pos-1]][-1]
        counts.append(sum(q in marks for q in actual[:p]))
        rest = canonical[pos:pos+length-1]
        if j == 1:
            assert rest[1:-2] == [(0, 0, 0, 0, 0, 0)]
        if j >= 2:
            assert rest[1:-2] == [(0, 1, 0, 0, 0, 0)] + [
                (0, 1, 0, 0, 0, 1)]*(j-2) + [(0, 0, 0, 0, 0, 1)]
    for i in range(2, len(counts)-1):
        assert counts[i+1]-counts[i] == c+(i-1)*e
        stats["differences"] += 1
    stats["densities"] += 1


def segment(free, use_w, how_many):
    """Use f as an atom. On W stop at its first push, then descend."""
    t, env, stack, pos = free, (), [], ()
    data = []
    clock = s = 0
    for _ in range(10000):
        clock += 1
        if t == -1:
            assert len(stack) == 1
            t, env, start, pos = stack.pop()
            data.append((s, clock+1-start, "last"))
            # Inserted W supplies another permanent push immediately.
            # Inserted I instead pops the argument and looks it up.
            clock += int(not use_w)
            s += 1
            if s == how_many:
                return data
        elif isinstance(t, int):
            t, env, _, pos = env[t]
        elif len(t) == 1:
            a = stack.pop()
            if not stack:
                data.append((s, clock+1-a[2], "earlier"))
            env = (a,)+env
            t, pos = t[0], pos+(0,)
        else:
            stack.append((t[1], env, clock, pos+(1,)))
            t, pos = t[0], pos+(0,)
    raise AssertionError("UNKNOWN segment")


def fill(t, f):
    if isinstance(t, int):
        return f if t == -1 else t
    return tuple(fill(s, f) for s in t)


def dispatch(p, expected):
    d = segment(p, False, 30)
    assert d == segment(p, True, 30)
    marks = {q for q in nodes(p) if at(p, q) == -1}
    seq, rows = sequence(fill(p, I), len(d), marks)
    assert [(s, n) for s, n, _ in d] == [(s, n) for _, s, n in rows]
    # Direct first W run, including the immediate second push.
    prefix = list(visits(fill(p, app(O, I)), len(seq)))
    overall = [j for j, e in enumerate(prefix) if e.pos in marks]
    assert len(overall) == 1
    q = overall[0]
    assert prefix[q].kind == "push" and prefix[q].height == 1
    index = next(i for i, (_, _, kind) in enumerate(d) if kind == "last")
    assert q+2-rows[index][0] == d[index][1]
    assert max(n for s, n, kind in d if kind == expected) >= 25
    stats["last_pushes"] += sum(kind == "last" for _, _, kind in d)
    stats["earlier_pushes"] += sum(kind == "earlier" for _, _, kind in d)


def cycle(r, c):
    labels = [lam(r, r-i-1) for i in range(r)]
    rot = lam(1, app(0, *labels[1:], labels[0]))
    # Observe actual return under c uses of a free f at each round.
    # Bind f outside both copies. It is de Bruijn index 2 in a driver.
    t = lam(1, build(rot, labels[0], 2, c, 0))
    initial = t
    for j in range(2*r):
        t, _ = change(t, (0, 0))
        t, _ = change(t, (0,))
        cur = (0,)+(1,)*c
        for q in [()] + [(0,)*h for h in reversed(range(r))]:
            t, _ = change(t, cur+(1,)+q)
        assert t == lam(1, rep(c, 0, build(rot, labels[(j+1) % r], 2, c, 0)))
        t = lam(1, at(t, cur))
        assert (t == initial) == ((j+1) % r == 0)
        stats["state_updates"] += 1
    # R^j rotates by j. Count candidate gaps on this specific schedule.
    for k in range(1, 37):
        hit = any(c*j == k and j % r == 0 for j in range(1, k+1))
        assert hit == (k % (c*r) == 0)
        stats["specific_schedule"] += 1
    stats["rotations"] += 1


def tests():
    for c, e, r, x in product(range(4), range(4), [I, O], [I, O]):
        density(c, e, r, x)
    for r in range(1, 8):
        for c in (1, 2, 3):
            cycle(r, c)
    dispatch(build(I, I, -1, 1, 0), "earlier")
    driver = lam(2, app(0, app(1, 1, 0)))
    dispatch(app(driver, driver, -1), "last")
    for p in (I, O, app(O, I)):
        left = build(O, lam(1, p), I, 0, 0)
        right = build(I, lam(1, p), I, 0, 0)
        assert list(visits(left, 1000)) == list(visits(right, 1000))
        stats["same_visits"] += 1000


if __name__ == "__main__":
    tests()
    print(dict(sorted(stats.items())))
