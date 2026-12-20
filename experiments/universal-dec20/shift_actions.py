"""Checks of §§103–106. Finite functions and pure beta are distinct tests."""

from collections import defaultdict
from itertools import combinations, product
from math import gcd

from block_shifts import F, I, X, apps, head, power
from replay import app, at, graft, lam, shift
from words import substitute_free


def comp(p, q):
    return tuple(p[y] for y in q)


def table(n):
    space = list(product(range(n), repeat=n))
    ids = tuple(range(n))
    laws = comparisons = compositions = changes = lost = 0
    for f in space:
        fs = [ids]
        for _ in range(48):
            fs.append(comp(f, fs[-1]))
        pairs = defaultdict(list)
        for p in space:
            for s, t in product(range(4), repeat=2):
                if comp(p, fs[s]) != comp(f, comp(p, fs[t])):
                    continue
                pairs[p].append((s, t))
                laws += 1
                # Literal return-time check, allowing nonleast periods.
                for m in range(1, 10):
                    reduced = m // gcd(m, s-t)
                    for x in ids:
                        if fs[m][x] == x:
                            assert fs[reduced][p[x]] == p[x]
                            changes += m != reduced
        for p, witness in pairs.items():
            for (s, t), (u, v) in combinations(sorted(witness, key=lambda z: z[0]-z[1]), 2):
                k = t+u-s-v
                if not k:
                    continue
                comparisons += 1
                b = comp(p, fs[s+v])
                assert comp(b, fs[k]) == b == comp(fs[k], b)
                if comp(fs[k], p) != p:
                    lost += 1
        # One witness per shift and action suffices for the multiplication test.
        reps = [(p, s, t) for p, ws in pairs.items()
                for s, t in {a-b: (a, b) for a, b in ws}.values()]
        for (p, s, t), (q, u, v) in product(reps, repeat=2):
            w = max(s, t) * v
            l, r = w+s*(u-v), w+t*(u-v)
            assert l-r == (s-t)*(u-v) and min(l, r) >= 0
            pq = comp(p, q)
            assert comp(pq, fs[l]) == comp(f, comp(pq, fs[r]))
            compositions += 1
    return laws, comparisons, compositions, changes, lost


def tuple_term(xs):
    return lam(apps(0, *(shift(x, 1) for x in xs)))


def rot(n, j):
    a = [n-1-i for i in range(n)]
    body = tuple_term(a[j:] + a[:j])
    for _ in a:
        body = lam(body)
    return lam(app(0, body))


def live(t, d):
    if isinstance(t, int):
        return t == d
    return any(live(x, d+(len(t) == 1)) for x in t)


def relevant(t):
    if isinstance(t, int):
        return True
    if len(t) == 1:
        return live(t[0], 0) and relevant(t[0])
    return all(relevant(x) for x in t)


def pure():
    tests = partial = 0
    for n in range(2, 9):
        c = lam(lam(apps(1, 1, power(n, 0))))

        def tag(y):
            return tuple_term([apps(c, c, power(i, y)) for i in range(n)])

        for j in range(n):
            r = rot(n, j)
            u = lam(lam(app(F, apps(1, 1, app(r, 0)))))
            y = apps(u, u, tag(X))
            assert relevant(lam(substitute_free(apps(u, u, tag(0)), F, I)))
            out = head(y, 2)
            rotated = head(out[1][1], n+2)
            # Upgrade the wrapped entries once, by n, under the tuple binder.
            for i in range(n-j, n):
                pos = (0,) + (0,)*(n-1-i) + (1,)
                b = apps(c, c, power(i+j-n, X))
                assert at(rotated, pos) == b
                rotated = graft(rotated, pos, head(b, 2))
            assert graft(out, (1, 1), rotated) == app(F, apps(u, u, tag(power(j, X))))
            # Compare the separate input period, without using rotation.
            t = tag(X)
            for i in range(n):
                pos = (0,) + (0,)*(n-1-i) + (1,)
                t = graft(t, pos, head(at(t, pos), 2))
            assert t == tag(power(n, X))
            tests += 1
            for s, z in product(range(10), repeat=2):
                # At the rigid Omega probe, the tuple rotates by j per turn.
                lhs = [(s+k) % n for k in range(n)]
                rhs = [(z+k) % n for k in range(n)]
                shifted = lhs[j:] + lhs[:j]
                assert (rhs == shifted) == ((s-z+j) % n == 0)
                partial += 1
    print("Literal beta controls", tests, "residue comparisons", partial)


def primes():
    checks = repeated = 0
    for g in range(1, 55):
        for c, e in product(range(-5, 6), repeat=2):
            d = g
            turns = 0
            while gcd(d, c*e) != 1:
                d //= gcd(d, c*e)
                turns += 1
            repeated += turns > 1
            for m in range(1, 55):
                bound = gcd(m, g)
                while gcd(bound, c*e) != 1:
                    bound //= gcd(bound, c)
                    bound //= gcd(bound, e)
                assert bound == gcd(m, d)
                checks += 1
    print("Prime removal", checks, "including", repeated, "sets needing repeated removal")


def rotations():
    counts = tests = levels = 0
    for size in range(1, 4):
        ids = tuple(range(size))
        for f in product(ids, repeat=size):
            for n in range(1, 5):
                states = tuple(product(ids, repeat=n))
                out = states
                for m in range(1, 11):
                    out = tuple(z[1:]+(f[z[0]],) for z in out)
                    g = gcd(m, n)
                    r = ids
                    for _ in range(m//g):
                        r = comp(f, r)
                    base = {i for i in ids if r[i] == i}
                    fixed = {z for z, w in zip(states, out, strict=True) if z == w}
                    assert len(fixed) == len(base)**g
                    # 0,...,g-1 are representatives of the cycles.
                    assert {z[:g] for z in fixed} == set(product(base, repeat=g))
                    counts += 1
    for nu in range(1, 31):
        for n in range(1, 20):
            # Solve the simultaneous congruences by exhausting the residues.
            mods = []
            rest = nu
            mult = 1
            for p in range(2, nu+1):
                u = 1
                while rest % p == 0:
                    rest //= p
                    u *= p
                if u == 1:
                    continue
                v = 1
                while n % (p*v) == 0:
                    v *= p
                mult *= v
                mods.append((u, v))
            e = [next(x for x in range(nu)
                      if all(((n//v)*x - i//v) % u == 0 for u, v in mods))
                 for i in range(n)]
            bound = nu*mult
            for t in range(1, bound+2):
                q = gcd(nu, t//gcd(t, n))
                assert (q == nu) == (t % bound == 0)
                levels += 1
                # Apply rotation to the entire phase tuple from one start.
                current = tuple(z % q for z in e)
                actual = current
                for _ in range(t):
                    actual = actual[1:] + ((actual[0]+1) % q,)
                assert actual == current
                tests += 1
    print("Power counts", counts, "bounds", levels, "phase tuples", tests)


if __name__ == "__main__":
    results = [table(n) for n in range(1, 4)]
    counts = tuple(map(sum, zip(*results)))
    assert counts[-1] > 0
    print("Finite laws, pairs, compositions, smaller bounds, lost without prefix", counts)
    pure()
    primes()
    rotations()
