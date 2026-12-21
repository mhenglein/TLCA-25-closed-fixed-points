"""Finite controls for §§177-179. Run with python3.12 -B.

The literal tag test substitutes I for a continuing operator with fixed
coordinate input and K I for a stop. The other tests use finite tuples of
bits. They do not simulate program self-reference or decide nontermination.
"""
from collections import Counter
from itertools import combinations, product

from cuts import D, I, app, lam
from omega_row import LIT, tag as outer
from one_state import orbit
from recurrent import pack, pi
from self_row import GET, KEY, send, ski, tag
from state_calls import Calls, leaf

tests = Counter()
K, R = pi(2, 0), pi(2, 1)
letters = (send(tag(("K", "I")), I), send(tag(("I", ("K", "I"))), I))
assert letters[0] != letters[1]


def run(t):
    return Calls().reify(leaf(t))


def update():
    # Use the actual fixed representatives of delta in §177.2.
    for a in letters:
        assert run((a, a)) == a
        tests["donors"] += 1
    s = outer(ski(D))
    w = orbit([LIT])
    for n in range(1, 4):
        for live in product((False, True), repeat=n):
            guards = [I if bit else (I,) for bit in live]
            r = ski(lam(1, pack(*[(g, (0, pi(n, i)))
                                 for i, g in enumerate(guards)])))
            p = tag(r)
            for x in product(letters, repeat=n):
                q = [t if here else I for t, here in zip(x, live)]
                t = send(s, pack(w, send(p, pack(*q))))
                # Check the nested state and the T pair separately. Do
                # not normalize the divergent letter or its infinite tail.
                u = app(t, t, LIT)
                assert run((u, KEY)) == s
                v = app(u, GET, R)
                assert run((v, KEY)) == p
                assert run((v, GET)) == pack(*q)
                assert run(app(send(p, pack(*x)), send(p, pack(*x)), GET)) == pack(*q)
                tests["updates"] += 1


def labels(n):
    if n == 0:
        yield ()
    else:
        for t in labels(n-1):
            for i in range(max(t, default=-1)+2):
                yield t+(i,)


def cuts():
    for m in range(2, 8):
        pairs = list(combinations(range(m), 2))
        masks = [(0,)+tail for tail in product((0, 1), repeat=m-1) if any(tail)]
        for t in labels(m):
            # The coordinates surviving exactly the enumerated equalities.
            alive = [x for x in masks if all(t[a] != t[b] or x[a] == x[b]
                                              for a, b in pairs)]
            names = [tuple(x[j] for x in alive) for j in range(m)]
            for a, b in pairs:
                assert (names[a] == names[b]) == (t[a] == t[b])
                tests["cut_pairs"] += 1
            tests["partitions"] += 1


def command():
    for d in range(1, 7):
        words = list(product((0, 1), repeat=d))
        words[1], words[-1] = words[-1], words[1]
        for j in range(d):
            replies = [(x[j],)*d for x in words]
            assert set(replies) == set(words[:2])
            for i, x in enumerate(words):
                assert replies[i] == words[x[j]]
                tests["replies"] += 1
        for a, b in combinations(words, 2):
            j = next(i for i in range(d) if a[i] != b[i])
            assert {words[a[j]], words[b[j]]} == set(words[:2])
            tests["collisions"] += 1
        if d > 1:
            # At any fixed coordinate, the projection fails to separate
            # some pair. The response has to depend on the collision.
            assert all(any(a[j] == b[j] for a, b in combinations(words, 2))
                       for j in range(d))
            tests["fixed_choices_fail"] += d
    assert run(app(pack(I, K), R)) == K
    swap = lam(1, pack((0, R), (0, K)))
    q = pack(I, K)
    assert run((swap, q)) != q and run((swap, (swap, q))) == q
    tests["period_two"] += 1


if __name__ == "__main__":
    update()
    cuts()
    command()
    print(dict(sorted(tests.items())))
