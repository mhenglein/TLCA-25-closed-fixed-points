"""Driver and terminal calculations for §§225–227.

Literal beta replay uses two substitution engines. Finite-state record
checks use disjoint sets and direct forward comparison. The abstract
states represent quotient elements, not a decision procedure for β.
"""
from collections import Counter
from itertools import product

from argument_row import cells
from cuts import D, I, O, app, lam
from omega_row import K, LIT, R, driver
from payload_cut import count_sites, seed
from recurrent import count, fire
from replay import shift, substitute

tests = Counter()
B = driver(O)


def partial(p):
    return ((O, app(0, p, 0)),), B


def raw(s):
    v = shift(s, 1)
    return app(v, v, app(0, I, I))


def driver_steps(data):
    for p in data:
        a = partial(p)
        assert count_sites(a) == count_sites(p)
        s = substitute(p, B)
        b = fire(a, ())
        assert b == (O, app(B, s, B))
        c = fire(b, (1, 0))
        assert c == (O, partial(raw(s)))
        assert count_sites(c) == 2*count_sites(s)
        tests["terminals"] += 1
        # The reading substitutes B for d, not B for each free name.
        u = substitute(raw(s), B)
        assert u == app(s, s, app(B, I, I))
        if p == 0:
            assert s == B
        tests["record"] += 1


def word_steps(data):
    for p, q in product(data, repeat=2):
        u, v = (cells((0, 0), p),), (cells((0, 0), q),)
        assert count_sites((u, v)) == count_sites(p)+count_sites(q)
        first = fire((u, v), ())
        assert first == cells((v, v), substitute(p, v))
        nxt = fire(first, (0, 1))
        assert nxt == cells((v, v), substitute(p, v), substitute(q, v))
        assert nxt[0][1][0][1][1] == v
        if p != q:
            assert nxt[0][1][0][1][0] != u
            tests["left_lost"] += 1
        tests["right_kept"] += 1


def finite():
    for size in range(1, 5):
        d = range(size)
        limit = 3 + size**2
        for f in product(d, repeat=size):
            parent = {}

            def root(x):
                while x in parent:
                    x = parent[x]
                return x

            for j, t in product(range(limit), d):
                a, b = root((j, t)), root((j+1, f[t]))
                if a != b:
                    parent[a] = b

            def run(x, i):
                for _ in range(i):
                    x = f[x]
                return x

            for s, t in product(d, repeat=2):
                met = any(run(s, i) == run(t, i) for i in range(size**2+1))
                shared = any(run(s, i) == run(t, j)
                             for i, j in product(range(size+1), repeat=2))
                if shared and not met:
                    tests["asynchronous_only"] += 1
                for a, b in product(range(4), repeat=2):
                    left = root((a, run(s, a)))
                    right = root((b, run(t, b)))
                    assert (left == right) == met
                    tests["openings"] += 1

                for e in range(4):
                    left = root((1+e, f[s]))
                    right = root((1, f[t]))
                    expected = any(run(s, i) == run(t, i+e)
                                   for i in range(size**2+1))
                    assert (left == right) == expected
                    if s == t and e and expected and run(t, e) != t:
                        tests["transient"] += 1
                    tests["shift"] += 1
            tests["functions"] += 1

    assert tests["asynchronous_only"] and tests["transient"]


if __name__ == "__main__":
    operands = [0, (0, -1), (-1, 0), (0, 0), I, D, K, R, O, LIT,
                lam(1, (1, 0)), seed(I, K), (0, seed(D, O)), raw(-1)]
    driver_steps(operands)
    word_steps(operands)
    finite()
    tests.update(count)
    print(dict(sorted(tests.items())))
