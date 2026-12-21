"""Small controls for §§117–120. No search for absence of a beta proof."""
from collections import Counter
from itertools import product, combinations
from math import gcd
from cuts import I, O, app, lam, at, change, visits, nodes, path, expand
from unused_state import sequence, rep

stats = Counter()
a = lam(1, app(0, lam(2, app(1, 0))))


def code(t):
    def enc(u, d):
        if isinstance(u, int):
            assert 0 <= u < d
            return u
        if len(u) == 1:
            return lam(1, enc(u[0], d+1))
        return app(d, enc(u[0], d), enc(u[1], d))
    return lam(1, enc(t, 0))


def normal(u):
    return not any(isinstance(v, tuple) and len(v) == 2
                   and isinstance(v[0], tuple) and len(v[0]) == 1
                   for v in (at(u, p) for p in nodes(u)))


def take(t, p):
    stats["steps"] += 1
    return change(t, p)[0]


def one(t, c, x, r):
    for q in ((0, 0), (0,), ()):
        t = take(t, q)
    assert t == stage(c, app(a, c, x))
    # Only decode the normal code in the state, without touching x or r.
    t = take(t, (1, 0))
    t = take(t, (1, 0))
    def restore(t, u, p):
        if isinstance(u, int):
            return t
        if len(u) == 1:
            return restore(t, u[0], p+(0,))
        t = take(t, p+(0,))
        t = take(t, p)
        t = restore(t, u[0], p+(0,))
        return restore(t, u[1], p+(1,))
    t = restore(t, r, (1, 0))
    assert t == stage(c, app(r, x))
    return t


def stage(c, x, f=I, mul=0, extra=0):
    d = lam(3, rep(mul, f, app(2, rep(extra, f, 2), 1, app(1, c, 0))))
    return app(d, d, a, x)


def pulse(r, x):
    c = code(r)
    t = stage(c, x)
    assert normal(c) and normal(a) and normal(at(t, (0, 1)))
    one(t, c, x, r)
    # Check each pending level with the closure machine directly.
    pushes, counts = [], [0, 0, 0]
    for i, evt in enumerate(visits(t, 3000)):
        h = evt.height
        if evt.kind == "push":
            assert h == len(pushes) < 3
            pushes.append(i)
        elif evt.kind == "pop":
            start = pushes.pop()
            level = h-1
            assert i-start+1 == counts[level]+6-2*level
            counts[level] += 1
            stats["slots"] += 1
            if counts[0] == 24:
                break
    assert counts == [24]*3, "UNKNOWN prefix"

    canonical, rounds = sequence(t, 15)
    for mul, extra in product(range(3), repeat=2):
        raw = stage(c, x, -1, mul, extra)
        marked = {p for p in nodes(raw) if at(raw, p) == -1}
        iterm = stage(c, x, I, mul, extra)
        ps = []
        for pos in ((0, 0, 0), (0, 0, 1)):
            body = pos+(0,)*3
            ps += [body]*mul + [body+(0, 0, 1)]*extra
        out, words = path(iterm, ps)
        assert out == t
        actual, _ = sequence(iterm, 16*(1+mul))
        expanded = expand(words, canonical)
        assert actual[:len(expanded)] == expanded
        totals = [sum(k in marked for k in expand(words, canonical[:q]))
                  for q, _, _ in rounds]
        for i in range(2, len(totals)-1):
            assert totals[i+1]-totals[i] == mul+(i-1)*extra
            stats["differences"] += 1
        stats["samples"] += 1


def arithmetic():
    # Every functional graph up to size four, including transients.
    for n in range(1, 5):
        for tab in product(range(n), repeat=n):
            seen = []
            for x in range(n):
                seq = [x]
                for _ in range(2*n+13):
                    seq.append(tab[seq[-1]])
                orbit = set(seq)
                targets = {i for i in orbit if tab[i] == i}
                assert len(targets) <= 1
                assert bool(targets) == (seq[n+1] == seq[n])
                periods = {k for k in range(1, 13)
                           if any(seq[j] == seq[j+k] for j in range(n+1))}
                if gcd(*periods) == 1:
                    assert targets
                if x not in targets and targets:
                    stats["transients"] += 1
                if not targets:
                    stats["longer_period"] += 1
                for o, hits in seen:
                    if o & orbit:
                        assert targets == hits
                        stats["meet"] += 1
                seen.append((orbit, targets))
                stats["orbits"] += 1
    assert gcd(6, 10, 15) == 1
    assert all(gcd(*p) > 1 for p in combinations((6, 10, 15), 2))


def merges():
    # Finite analogue of the same-group test at each command.
    for n in range(1, 6):
        for groups in product(range(3), repeat=n):
            for endpoints in product(range(2), repeat=n):
                conflict = any(groups[i] == groups[j] and endpoints[i] != endpoints[j]
                               for i, j in combinations(range(n), 2))
                replies = sum(all(r[g] == d for g, d in zip(groups, endpoints))
                              for r in product(range(2), repeat=3))
                assert (replies == 0) == conflict
                stats["conflict" if conflict else "reply"] += 1
    assert (0, 0) != (0, 1)
    # Q(x,y) = (x == y) can hold at repeated names, but fails at (0,1).
    assert not any((t, t) == (0, 1) for t in (0, 1))


def tests():
    for r, x in product((I, O, a, lam(1, I), lam(1, app(0, 0))), (I, O)):
        pulse(r, x)
    # Same execution at different code spellings. Both decode to K I.
    codes = [lam(1, app(0, lam(2, I), t)) for t in (I, lam(1, app(0, 0)))]
    assert codes[0] != codes[1]
    for c in codes:
        assert normal(c)
        y = app(a, c)
        for p in ((), (), (0,), (), ()):
            y = take(y, p)
        assert y == lam(1, I)
    assert list(visits(stage(codes[0], I), 375)) == list(visits(stage(codes[1], I), 375))
    arithmetic()
    merges()


if __name__ == "__main__":
    tests()
    print(dict(sorted(stats.items())))
