"""Controls for the gate-operand test. Python 3.10+, one process.

The label on an abstraction ends with its original node number.
Read that number independently of the stars and compare it on
the two sides of the distinguished payload. No beta-inequality oracle.
"""
from collections import Counter
from itertools import count

from box_words import fire, number, plain, stats
from check import ap, counts, fields, i, k, k2, lam, pair, parse, step
from direct_words import find, gate, generators, mark, p, rule, sides, start, stream, tag
from power_paths import fixture
from shared_gate import enter
from single_gate import successor, zero


def at(u, path):
    for j in path:
        u = u[1][j]
    return u


def heads(u, at_root, steps):
    for _ in range(steps):
        path = at_root
        fun = at(u, path)[1][0]
        while not lam(fun[1]):
            path += (0,)
            fun = fun[1][0]
        u = fire(u, path)
    return u


def literal(template, x, y):
    f, g = generators(template)
    one = successor(zero, template)
    code = (f"λx y a.{f} {f} {g} {zero} (a y) "
            f"(({f} {f} {g} {one} (a x) ({g} {f} {g} {one})) "
            f"({g} {f} {g} {zero}))")
    return enter(ap(parse(code), x, y), 2)


def reg(rows, x):
    t = ap(stream, stream, x)
    for s in reversed(rows):
        t = pair(s, t)
    return t


def fun(rows):
    # In the body under r,v,w only r and w are used.
    inner = ap(2, 2, 0)
    aux = ap(ap(0, k), ap(i, tag, tag, reg(rows, ap(0, k2)), i))
    bod = pair(*(literal(f, inner, aux) for f in sides))
    selector = ap(0, k)
    return ((ap((bod,), pair(selector, ap(selector, p))),),)


def origins(t):
    w, s = t
    if lam(s):
        yield w[-1]
    if not isinstance(s, int):
        for u in s:
            yield from origins(u)


def arrows(left, right):
    target = plain(right)
    sites = list(find(plain(left), target))
    assert len(sites) == 2
    return set().union(*(set(zip(origins(at(left, a)), origins(right), strict=True))
                         for a in sites))


def shift(m):
    # Get the literal F' powers by reductions of P and its copies.
    rows = [p]
    for _ in range(m):
        def advance(u):
            if u == p:
                return step(gate)
            return u if isinstance(u, int) else tuple(map(advance, u))
        rows.append(advance(rows[-1]))

    t = pair(i, rows[-1])
    n = fun(rows[:-1])
    x = ap(n, n, t)
    orig = number(x, count())
    data = set(origins(at(orig, (1,))))
    left_code = set(origins(at(orig, (0,0))))
    right_code = set(origins(at(orig, (0,1))))
    assert not left_code.intersection(right_code | data)
    left = heads(orig, (), 2)
    left = heads(left, (1,0,0,1), 3)
    left = heads(left, (1,0,1), 4)
    assert plain(at(left, (1,))) == pair(i, p)

    paid = Counter()
    for j in range(m):
        # The two preliminary head steps at each P are free.
        paths = list(find(plain(at(left, (1,0,1))), p))
        assert len(paths) == 2**j
        paths = [(1,0,1)+path for path in paths]
        operand = set()
        for path in paths:
            left = heads(left, path, 2)
            g = at(left, path)
            assert plain(g) == gate and lam(g[1][1][1])
            operand.add(g[1][1][0][-1])
            left = mark(left, path)
        assert len(operand) == 1 and operand <= left_code
        paid.update(operand)
        for path in paths:
            left = fire(left, path)
        assert plain(at(left, (1,))) == pair(i, rows[j+1])
    assert len(paid) == 1 and max(paid.values()) == m

    # Supply w once to both fields, then inspect just the two auxiliary
    # entries. Keep each recursive copy of N N t uncontracted.
    left = fire(left, ())
    for proj in (k, k2):
        locs = list(find(plain(left), ap(t, proj)))
        assert len(locs) == 2
        for path in locs:
            left = heads(left, path, 3)
            if proj == k:
                left = fire(left, path[:-1])

    expected = reg(rows[:-1], rows[-1])
    current = start
    end = ()
    for _ in range(m):
        # Follow just the literal stream tail.
        current = enter(current, 2)
        assert current[0][0] == expected_at(expected, end)[0][0]
        current = current[0][1]
        end += (0,1)
    assert current == expected_at(expected, end)

    expected_aux = ap(i, tag, tag, expected, i)
    for f, got in zip(sides, fields(plain(left)), strict=True):
        assert got == literal(f, x, expected_aux)

    # The exterior contains the mark, and m>1 exceeds the root-only
    # budget even when its letter condition succeeds.
    checks = rule(left, (orig, orig))
    assert checks == (False, True)
    edges = arrows(left, orig)
    assert all(y in data for x0, y in edges if x0 in paid or x0 in data)
    rank = {s: m if s in left_code | right_code else 0 for s in origins(orig)}
    assert all(rank[s] >= rank[z] + paid[s] for s,z in edges)
    assert any(s in paid for s,z in edges)
    print("rounds", m, "arrows", len(edges), "earlier letter tests", checks)


def expected_at(t, path):
    for j in path:
        t = t[j]
    return t


def control():
    orig = number(p, count())
    s = at(orig, (1,))[0][-1]
    left = heads(orig, (), 3)
    edges = arrows(left, orig)
    assert (s,s) in edges
    paid = Counter([s])
    rank = {a0: 0 for a0 in origins(orig)}
    assert not all(rank[x] >= rank[y]+paid[x] for x,y in edges)
    stats["charged self edges"] += 1


if __name__ == "__main__":
    fixture()
    control()
    for m in (1,2,3):
        shift(m)
    print("PASS", stats, counts["standard and diagonal probes"], "probes")
