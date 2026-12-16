"""§87. The three intermediate transmissions between two openings.

Run on the small list decoders. Use one pair of bits for each event and
check ordinary erasure on each firing, including under the data argument.
"""
from collections import Counter
from itertools import count

from box_words import number, plain
from check import ap, counts, i, ident, lam, parse, step, sub
from direct_words import find, sides
from early_suffix import go
from late_width import build, lab, probe
from origin_cycles import at

stats = Counter()


def decorate(t):
    w, u = t
    return (w[0], 0, 0), u if isinstance(u, int) else tuple(map(decorate, u))


def add(t, a, b):
    (s, x, y), u = t
    return (s, x | a, y | b), u


def lift(t, n, k=0):
    w, u = t
    if isinstance(u, int):
        return w, u+n if u >= k else u
    return w, tuple(lift(c, n, k+lam(u)) for c in u)


def fill(t, v, n=0):
    (s, x, y), u = t
    if isinstance(u, int):
        if u == n:
            return add(lift(v, n), x, y)
        return (s, x, y), u-(u > n)
    return (s, x, y), tuple(fill(c, v, n+lam(u)) for c in u)


def fire(t, path, log):
    w, u = t
    if path:
        return w, tuple(fire(c, path[1:], log) if j == path[0] else c
                        for j, c in enumerate(u))
    ((s, a, b), (m,)), v = u
    bit = 1 << len(log)
    log.append((w[0], s, a, b))
    v0 = add(v, a | bit, b)
    z = add(fill(m, v0), w[1] | a, w[2] | b | bit)
    assert plain(z) == sub(plain(m), plain(v))
    stats["erased steps"] += 1
    return z


def link(log, j, k):
    _, _, a, b = log[k]
    return bool(a & (1 << j)), bool(b & (1 << j))


def literal(copies, directions):
    p, gate = build(copies)
    t = decorate(number(gate, count()))
    log = []
    for bit in directions:
        assert plain(t) == gate
        t = fire(t, (), log)
        a, b = find(plain(t), p)
        t = at(t, (a, b)[bit])
        # The pending operator has only the identity application.
        for loc in ((0, 0), (0,)):
            t = fire(t, loc, log)
    assert plain(t) == gate
    fire(t, (), log)
    for j in range(0, len(log)-1, 3):
        assert link(log, j, j+1)[0]
        assert link(log, j+1, j+2) == (True, True)
        assert link(log, j+2, j+3)[1]
        stats["necessary transmissions"] += 4
    assert len({x[1] for x in log[6::3]}) == 1
    assert len({x[1] for x in log[1::3]}) == 1
    assert len({x[1] for x in log[5::3]}) == 1
    period = 2 if directions[:2] == (0, 1) else 3
    for j in range(9, len(log)-3*period):
        assert log[j][:2] == log[j+3*period][:2]
        stats["period checks"] += 1


def branch(copies):
    _, gate = build(copies)
    g = gate[0]
    # D = (λx.x (λu v.G) I) (G I). Supply the constant branch.
    body = ap(0, ((g,),), i)
    data = ap((body,), gate)
    target = step(gate)
    # Same two-stage input as the theorem, kept once in each field.
    h0 = parse("λd r t v s.s "+" ".join(
        lab(ident, "(r r d v)", side, copies) for side in sides))
    h = step(ap(h0, data))
    x = ap(h, h, target, i)
    u = ap(h, h, data, i)
    a = go(number(x, count()), 0)
    assert plain(a) == u and plain(go(a, 1)) == u
    t = decorate(number(u, count()))
    log = []
    route = ((1,), (), (0,), (0, 0), (0,), ())
    for n, pth in enumerate(route):
        red = plain(at(t, (0, 1)+pth))
        assert (red == gate) == (n in (0, 5))
        t = fire(t, (0, 1)+pth, log)
    assert plain(t) == x
    # The last operator got the result bit only. No later abstraction
    # contracted on this path ever got the argument bit from step zero.
    assert link(log, 0, 5) == (False, True)
    assert all(not link(log, 0, j)[0] for j in range(1, 6))
    assert all(any(link(log, j, k)) for j, k in ((0, 2), (2, 3), (3, 4), (4, 5)))
    stats["failed six-step returns"] += 1


if __name__ == "__main__":
    for m in (1, 2):
        probe(m)
        literal(m, (0, 1)*4)
        literal(m, (1, 1, 0)*3)
        branch(m)
    assert counts["standard and diagonal probes"] == 12
    print("PASS", stats, "and 12 probes")
