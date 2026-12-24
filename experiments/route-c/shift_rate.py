"""Parallel pipelines in the field, and powers of signed tables."""
from itertools import product

from beta import app, lam
from copy_patterns import fire, get
from perfect import literal
import reference


def batch(t, paths):
    # Only old redexes. Use the same inside-first development in two reducers.
    named, _ = reference._named(t, [], 0)
    for p in paths:
        r = get(t, p)
        assert app(r) and lam(r[0])
    assert len(set(paths)) == len(paths)
    for p in sorted(paths, key=len, reverse=True):
        t = fire(t, p)
        named = reference._contract(named, p)
    assert t == reference._debruijn(named, [])
    return t


def pipeline(t, n, front):
    base = (0, 1) if front else (0, 1, 1)
    serial = t
    for i in range(n):
        head = base if front else base+(1,)*i
        for j in reversed(range(6 if front else 4)):
            serial = fire(serial, head+(0,)*j)
    if front:
        for i in range(n):
            t = batch(t, [base+(0,)*(5+10*i)])
        for j in reversed(range(5)):
            t = batch(t, [base+(0,)*(j+2*(j+1)*i) for i in range(n)])
    else:
        for i in range(n):
            for j in (3, 2):
                t = batch(t, [base+((0,)*4+(1,))*i+(0,)*j])
        for j in (1, 0):
            t = batch(t, [base+((0,)*(2*(j+1))+(1,))*i+(0,)*j
                          for i in range(n)])
    assert t == serial


def transform(g, w):
    return tuple(a+g.get(w[:i], 0) for i, a in enumerate(w))


def compose(g, h):
    # g after h. Reconstruct preimages one digit at a time.
    out = h.copy()
    for w, offset in g.items():
        u = ()
        for a in w:
            u += (a-h.get(u, 0),)
        out[u] = out.get(u, 0)+offset
    return {w: c for w, c in out.items() if c}


def cost(c):
    return max(c, -2*c)


def check(g):
    rate = max((cost(c) for w, c in g.items() if transform(g, w) == w),
               default=0)
    radius = max([abs(d) for w in g for d in w]+[1])
    budget = sum(map(abs, g.values()))
    power = {}
    for n in range(1, 13):
        power = compose(g, power)
        assert max(map(cost, power.values()), default=0) >= n*rate
        probes = {(), (1,), (0, 1), (1, 0, -2)} | set(power)
        for w in probes:
            z = w
            for _ in range(n):
                z = transform(g, z)
            assert z == transform(power, w)
        for w, c in power.items():
            move = next((i for i in range(len(w)) if g.get(w[:i], 0)), None)
            if move is None:
                assert c == n*g[w] and cost(c) <= n*rate
            else:
                assert abs(c) <= budget
                v = g[w[:move]]
                # In right coordinates the moving column ranges from
                # -n*v to zero, with a fixed margin on both sides.
                x = w[move]
                assert min(-n*v, 0)-radius <= x <= max(-n*v, 0)+radius
                assert all(abs(d) <= radius+budget for d in w[move+1:])


if __name__ == '__main__':
    _, field, _ = literal(2)
    for n in range(1, 9):
        pipeline(field, n, True)
        pipeline(field, n, False)
    print('16 literal pipelines, two reducers, 1 to 8 blocks')
    prefixes = [(), (0,), (-1,), (0, 0), (-1, 0), (0, 1, -2)]
    for values in product(range(-1, 2), repeat=len(prefixes)):
        check({w: v for w, v in zip(prefixes, values) if v})
    check({(): -4, (2,): 33, (-2,): -17, (2, 4): -5})
    check({(1,): -3, (0,): 7, (1, 3, -2): 40})
    print('731 tables, 12 powers each')
