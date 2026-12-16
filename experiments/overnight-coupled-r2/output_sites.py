"""§91. Discard the register only after checking the two proof arms.

Use a genuine protected call inside a stream. Work in the register
then exceeds the required rate. Check the exclusions on the actual
left and right positions and a literal return at P as a control.
"""
from collections import Counter
from itertools import count, product

import same_binder as rank
import signal_order as trace
from box_words import plain, words
from check import ap, counts, ident, lam, parse, sub
from direct_words import find, sides
from late_width import build, lab, probe
from origin_cycles import at
from return_rates import pending

stats = Counter()
tail = (0, 1)
first = (0, 0, 1)
register = (1,)


def nodes(t):
    return {s for w in words(t) for s, _ in w}


def names(w):
    return {s for s, _ in w}


def outside(t, slot):
    if not slot:
        return set()
    a, u = t
    other = names(a)
    for k, c in enumerate(u):
        other.update(outside(c, slot[1:]) if k == slot[0] else nodes(c))
    return other


def step(t, loc, n, op):
    for _ in range(n):
        path = loc
        u = at(t, path)[1]
        while not lam(u[0][1]):
            path += (0,)
            u = u[0][1]
        t = op(t, path)
    return t


def expose(t, bit, op, exterior):
    root = step(t, (), 2, op)
    loc = (0, 1, 0) if bit else (0, 0, 1, 0)
    field = step(step(at(root, loc), (), 1, op), (1,), 1, op)
    payload = (0, 1, 1)
    if exterior is not None:
        exterior.update(names(root[0]))
        exterior.update(names(at(root, loc[:-1])[0]))
        exterior.update(outside(field, payload))
    return at(field, payload)


def both(t, route, speed, p, op, exterior=None):
    d = a = t
    for bit in route:
        d = expose(d, bit, op, exterior)
    n = speed*len(route)
    for j in range(n):
        slot = register+tail*j
        # C(t) unfolds on the right. Contract the B abstraction on t.
        a = step(a, slot, 2, op)
        a = step(a, slot+tail+register, 1, op)
    for j in range(n+1):
        # The jth register on the left must catch up with B^j(P).
        slot = register+tail*j+(first if j < n else register)
        assert plain(at(d, slot)) == p
        for _ in range(j):
            for path in list(find(plain(at(d, slot)), p)):
                d = step(d, slot+path, 3, op)
    assert plain(a) == plain(d)
    return d, a


def fixture(copies, route, speed):
    p, gate = build(copies)
    b, locs = pending(p, gate)
    block = parse("λb u t s.s t (u u (b t))")
    c = sub(block[0], b)
    z = "t"
    for _ in range(speed):
        z = "(λb.b p "+z+")"
    base = parse("λp r t s.s "+" ".join(
        lab(ident, "(r r "+z+")", side, copies) for side in sides))
    h = sub(base[0], p)
    v = ap(h, h, ap(c, c, p))
    original = trace.label(v, count())
    passive = nodes(at(original, register))
    exterior = set()
    d, a = both(original, route, speed, p, trace.fire, exterior)
    x, y = both(rank.label(v), route, speed, p, lambda t, loc: rank.fire(t, loc, []))
    assert plain(d) == plain(x) and exterior and not exterior & passive

    # Every common position having a passive left origin has a passive
    # right origin. This proves closure of the proposed exclusion.
    hits = 0
    best = scalar = 0
    seq = zip(words(d), words(a), words(x), words(y), strict=True)
    for left, right, u, w in seq:
        if names(right) & passive:
            hits += 1
            continue
        assert not names(left) & passive
        best = max(best, max(i-j for i, j in zip(u, w, strict=True)))
        scalar = max(scalar, max(len(w) for _, w in left)-max(len(w) for _, w in right))
        stats["retained"] += 1
    assert hits and best < 3*len(route)
    assert scalar == len(route)
    stats["excluded"] += hits
    stats["failed after restriction"] += 1

    # Without the restriction the initial I label in P travels back
    # to itself by each ordered choice, including the min test.
    n = speed*len(route)
    start = register+register+(0, 0, 0)
    source = at(original, start)[0][-1][0]
    assert source in passive
    end = register+tail*n+register+locs[0]*n+(0, 0, 0)
    assert at(a, end)[0] == ((source, ""),)
    assert at(y, end)[0] == rank.zero
    assert at(x, end)[0][1] == 3*n
    actual = {v for s, v in at(d, end)[0] if s == source}
    for bits in product("AR", repeat=n):
        assert "".join(bit+"RA" for bit in bits) in actual
        stats["register loops"] += 1


def positive(copies):
    # The second D plays no part in the first pair binder, but it
    # becomes the first D at each child. An attempted exclusion of
    # just this binder fails the closure test.
    p, gate = build(copies)
    t = trace.label(p, count())
    root = step(t, (), 3, trace.fire)
    assert plain(root) == plain(trace.enter(trace.label(gate, count()), 1))
    s = at(t, (0, 1))[0][0][0]
    assert s not in names(root[0])
    for loc in pending(p, gate)[1]:
        child = at(root, loc)
        assert plain(child) == p
        slot = (0, 0, 1)
        assert s in names(at(child, slot)[0]) and s not in names(at(t, slot)[0])
        assert s in names(step(child, (), 3, trace.fire)[0])
        stats["rejected bad masks"] += 1


if __name__ == "__main__":
    for size in (1, 2):
        probe(size)
        positive(size)
        for e in (1, 2):
            fixture(size, (0, 1), e)
    assert counts["standard and diagonal probes"] == 12
    print("PASS", stats, "with", trace.stats, rank.stats, "and 12 probes")
