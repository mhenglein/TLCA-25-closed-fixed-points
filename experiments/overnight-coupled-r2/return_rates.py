"""§88. Compare both arms of a fixedness proof by ranks.

Check the three pairs of transmission costs (1,1), (1,0), (0,1)
in parallel. No cost is charged merely for the length of a path.
"""
from collections import Counter

from box_words import lift, plain, words
from check import ap, counts, i, ident, lam, parse, step, sub
from direct_words import find, sides
from late_width import build, lab, probe
from origin_cycles import at

stats = Counter()
zero = (0, 0, 0)


def label(t):
    return zero, t if isinstance(t, int) else tuple(map(label, t))


def raise_to(t, rank):
    (a, b, c), u = t
    x, y, z = rank
    return (max(a, x), max(b, y), max(c, z)), u


def fill(t, v, n=0):
    r, u = t
    if isinstance(u, int):
        if u == n:
            return raise_to(lift(v, n), r)
        return r, u - (u > n)
    return r, tuple(fill(k, v, n+lam(u)) for k in u)


def fire(t, loc=()):
    a, u = t
    if loc:
        return a, tuple(fire(k, loc[1:]) if j == loc[0] else k
                        for j, k in enumerate(u))
    ((x, y, z), (m,)), v = u
    w = fill(m, raise_to(v, (x+1, y+1, z)))
    ans = raise_to(raise_to(w, (x+1, y, z+1)), a)
    assert plain(ans) == sub(plain(m), plain(v))
    stats["checked steps"] += 1
    return ans


def enter(t, n, loc=()):
    for _ in range(n):
        path = loc
        v = at(t, loc)[1]
        while not lam(v[0][1]):
            path += (0,)
            v = v[0][1]
        t = fire(t, path)
    return t


def gap(d, a):
    assert plain(d) == plain(a)
    out = [0, 0, 0]
    for l, r in zip(words(d), words(a), strict=True):
        for j in range(3):
            out[j] = max(out[j], l[j]-r[j])
        stats["positions"] += 1
    return tuple(out)


def pending(p, gate):
    # Abstract just the two payloads of the opening.
    z = step(gate)
    locs = list(find(z, p))
    assert len(locs) == 2

    def restore(t, loc=(), n=0):
        if loc in locs:
            return n
        if isinstance(t, int):
            return t
        return tuple(restore(c, loc+(j,), n+lam(t)) for j, c in enumerate(t))
    b = (restore(z),)
    assert step(ap(b, p)) == z
    return b, locs


def control(p, gate, directions):
    _, locs = pending(p, gate)
    t = label(gate)
    for j, bit in enumerate(directions):
        assert plain(t) == gate
        assert at(t, (0,))[0] == (3*j, 2*j, 2*j)
        child = at(fire(t), locs[bit])
        assert plain(child) == p
        t = enter(child, 2)
    # The second D copy can carry an extra unit on the argument channel.
    n = len(directions)
    assert gap(t, label(gate)) == (3*n, 2*n+1, 2*n)
    w = label(p)
    for bit in directions:
        w = at(enter(w, 3), locs[bit])
    assert gap(w, label(p)) == (3*n, 2*n, 2*n)
    stats["sharp comparisons"] += 1


def host(b, delay, copies):
    prefix = "z "*delay
    rec = "(r "+(ident+" ")*delay+"r (b t) v)"
    template = parse("λb "+prefix+"r t v s.s "+" ".join(
        lab(ident, rec, side, copies) for side in sides))
    return step(ap(template, b))


def compare(copies, delay, directions, extra):
    p, gate = build(copies)
    b, locs = pending(p, gate)
    h = host(b, delay, copies)
    t = label(ap(h, *([i]*delay), h, p, i))
    d, a = t, t
    origin = (0, 1)
    for bit in directions:
        d = enter(d, 3+delay)
        loc = (0, 1, 0) if bit else (0, 0, 1, 0)
        stage = enter(enter(at(d, loc), 1), 1, (1,))
        d = fire(at(stage, (0, 1, 1)), (0, 1))
        # On the right, open every still pending call in the register.
        for path in list(find(plain(at(a, origin)), p)):
            a = enter(a, 3, origin+path)
    g = gap(d, a)
    assert g[1] == len(directions), (delay, directions, g)
    if delay >= 3:
        assert g[0] >= 3*len(directions) and g[2] >= 2*len(directions)
    stats["compared returns"] += 1
    # Continue inside just one branch of the identical registers.
    path = origin + locs[0]*len(directions)
    for n in range(extra):
        assert plain(at(d, path)) == p
        d, a = enter(d, 3, path), enter(a, 3, path)
        path += locs[n % 2]
    assert gap(d, a) == g
    assert gap(at(d, path), at(a, path)) == zero
    if extra:
        assert max(gap(at(d, path), label(p))) >= 3*extra
    stats["shared extra openings"] += extra
    return g


if __name__ == "__main__":
    for m in (1, 2):
        probe(m)
        control(*build(m), (0, 1)*3)
        for delay in (0, 3, 7):
            for route in ((0, 1), (1, 0, 1)):
                compare(m, delay, route, 4)
    assert counts["standard and diagonal probes"] == 12
    print("PASS", stats, "and 12 probes")
