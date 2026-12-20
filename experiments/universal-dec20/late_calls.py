"""Small controls for §§107–112. Python 3.12, one process.

All explicit beta contractions are also checked with named substitution.
No bounded failure is interpreted as non-conversion.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

from slot_states import abs_on
from zero_power import (K, O, app, at, beta, count, lam, normal, power,
                        redexes, stats)


def inert(t, limit=200):
    # The closed zero below is Ω. Skip stationary steps in its copies.
    for _ in range(limit):
        p = next((q for q in redexes(t) if at(t, q) != O), None)
        if p is None:
            return t
        t = beta(t, p)
    raise RuntimeError("UNKNOWN: path exceeded bound")


def pack(*args):
    # All fields here are closed.
    return lam(1, app(0, *args))


def nested_calls():
    truth = (K, lam(2, 0))
    H = lam(1, app(O, 0))
    for bits in product(range(2), repeat=6):
        c, d = truth if bits[0] else truth[::-1]
        shared, u, v = (truth[i] for i in bits[1:4])
        left = (c if bits[4] else d, c if bits[5] else d)
        # Each one-sided call takes an operand containing the shared
        # variable and one or more variables of the opposite history.
        U = pack(u, shared, *left)
        V = (pack(shared, d, v), pack(d, d, shared, v))
        for erased in (False, True):
            def body(x, y, z):
                extra = app(lam(1, shared), z) if erased else z
                return pack(shared, x, z, y, extra, y)
            # First, second, third argument of E have indices 2,1,0.
            # body packages the fields under a binder. Construct this
            # part using an application to the literal tuple constructor.
            tup = lam(4, app(0, shared, 3, 1, 2,
                             app(lam(1, shared), 1) if erased else 1, 2))
            E = lam(3, app(tup, app(2 if bits[4] else 1, V[0]),
                           app(2 if bits[5] else 1, V[1]), app(0, U)))
            target1 = body(*left, app(H, U))
            target2 = body(app(H, V[0]), app(H, V[1]), d)
            assert inert(app(E, app(K, c), app(K, d), H)) == inert(target1)
            assert inert(app(E, H, H, app(K, d))) == inert(target2)
            # Replacing the whole opposite operand by a fixed default
            # loses data in the reading that retains the operator.
            assert inert(target1) != inert(body(*left, app(H, c)))
            stats["nested"] += 1


def essential(t, n):
    return all(any(t[i] != t[i ^ (1 << j)] for i in range(len(t)))
               for j in range(n))


@cache
def ok(a, b, post=True):
    # Slots outside a partial matching. First and last are the two
    # constant inputs. A failed implication supplies one reading of E.
    if any(a[-d] == d and any(z != d for z in b) for d in (0, 1)):
        return False
    if any(b[-d] == d and any(z != d for z in a) for d in (0, 1)):
        return False
    if post:
        for d in (0, 1):
            if a[-a[-d]] == d and any(a[-z] != d for z in b):
                return False
    return True


@cache
def restrictions(t, slots):
    rows = [[] for _ in range(1 << len(slots))]
    for i, c in enumerate(t):
        idx = sum(((i >> j) & 1) << l for l, j in enumerate(slots))
        rows[idx].append(c)
    return tuple(map(tuple, rows))


def truth_tables():
    tables = {n: list(product(range(2), repeat=2**n)) for n in range(4)}
    raw = sum(tables.values(), [])
    for a, b in product(raw, repeat=2):
        actual = len(set(a+b)) == 1
        assert ok(a, b) == actual
        stats["restrictions"] += 1
        stats["post needed"] += int(ok(a, b, False) and not actual)
    for n, ts in tables.items():
        tables[n] = [t for t in ts if essential(t, n)]
    for n, m in product(range(4), repeat=2):
        for r in range(min(n, m)+1):
            for s, t in product(combinations(range(n), r), permutations(range(m), r)):
                aa = [restrictions(a, s) for a in tables[n]]
                bb = [restrictions(b, t) for b in tables[m]]
                for a, b in product(aa, bb):
                    passes = all(ok(x, y) for x, y in zip(a, b))
                    assert passes == (n == m == r and a == b)
                    stats["partial bijections"] += 1
                    stats["passes"] += int(passes)


def transversal(sets, n):
    for size in range(n+1):
        for choices in combinations(range(n), size):
            mask = sum(1 << i for i in choices)
            if all(mask & s for s in sets):
                return size
    raise ValueError("empty support")


def rows():
    # All n-ary tables with 0 at all 0 and 1 at all 1.
    for n in range(1, 4):
        for middle in product(range(2), repeat=2**n-2):
            t = (0,)+middle+(1,)
            hits = [i for i, v in enumerate(t) if v]
            low = transversal(hits, n)
            high = set()
            all_hits = set()
            for word in range(1 << (n*n)):
                sub = [(word >> (n*j)) % (2**n) for j in range(n)]
                if t[sum(t[a] << j for j, a in enumerate(sub))]:
                    all_hits.add(word)
                if all(x == 0 or x in hits for x in sub):
                    if sum((x != 0) << j for j, x in enumerate(sub)) in hits:
                        high.add(word)
            assert high <= all_hits
            assert transversal(high, n*n) == low**2
            assert transversal(all_hits, n*n) >= low**2
            stats["trees"] += 1
            stats["growing"] += int(low > 1)
    # OR at two Church booleans under an actual diagonal.
    d = lam(4, app(3, 1, app(2, 1, 0)))
    f = lam(1, app(d, 0, 0))
    truth = (lam(2, 0), K)
    for i, j in product(range(2), repeat=2):
        assert normal(app(d, truth[i], truth[j])) == truth[i | j]
        stats["OR"] += 1
    for k in range(1, 7):
        expected = 0
        for _ in range(2**k):
            expected = app(-1, 1, expected)
        x = normal(power(f, k, -1), limit=2000)
        assert x == lam(2, expected) and count(x, -1) == 2**k
        stats["OR powers"] += 1


def asymmetric():
    # J = pair (guardR sharedL) (guardL sharedR). One call gets a
    # binder on the left and a variable on the right, and conversely.
    # Its operand is a direct shared hole on both sides. The separate
    # expressions erase opposite shared occurrences.
    binder = lam(2, K)
    a, b, c, d = -1, -2, -3, -4
    for depth in range(5):
        for swap in (False, True):
            def J(x, y, h, k):
                one, two = app(h, x), app(k, y)
                if swap:
                    one, two = two, one
                return lam(depth+1, app(0, one, two))
            for v, w in product((K, O, -5), repeat=2):
                L = J(a, b, app(binder, -6), c)
                R = J(a, b, d, app(binder, -7))
                assert count(inert(L), a) == 0 and count(inert(L), b) == 1
                assert count(inert(R), b) == 0 and count(inert(R), a) == 1
                assert inert(L) == inert(J(v, b, app(binder, -6), c))
                assert inert(R) == inert(J(a, w, d, app(binder, -7)))
                # A binder restoring the guard after a root expansion
                # differs from an inert placeholder.
                literal = J(a, b, -8, -9)
                assert count(inert(literal), a) == count(inert(literal), b) == 1
                stats["asymmetric"] += 1


def same_tree():
    # Literal prefixes at two operators, divergent or exposing a binder.
    # The extra labels below are closed and normal.
    for show in (False, True):
        def insert(term):
            return abs_on([-7], app(-7, term)) if show else app(O, term)

        def wrap(n, term):
            for j in range(n):
                term = insert(term)
            return term

        assert len({wrap(i, -1) for i in range(16)}) == 16
        for d in range(1, 6):
            driver = abs_on([-1, -2], wrap(d, app(-1, -1, -2)))
            seen = {}
            for value in (K, lam(1, 0)):
                start = app(driver, driver, value)
                for r in range(2*d+1):
                    frontier = {wrap(r, start)}
                    for n in range(6):
                        nxt = set()
                        for cur in frontier:
                            owner = (r % d, value)
                            assert seen.setdefault(cur, owner) == owner
                            choices = [p for p in redexes(cur) if at(cur, p) != O]
                            assert choices
                            for pos in choices:
                                nxt.add(beta(cur, pos))
                                stats["phase steps"] += 1
                            stats["branching phases"] += int(len(choices) > 1)
                            # Finish pending label applications only.
                            while True:
                                pos = next((p for p in redexes(cur)
                                            if at(cur, p) not in (O, (driver, driver))),
                                           None)
                                if pos is None:
                                    break
                                cur = beta(cur, pos)
                            assert cur in {wrap(r+d*j, start) for j in range(n+1)}
                        frontier = nxt
                assert sum(1 for r in range(2*d+1)
                           if seen[wrap(r, start)] == (0, value)) == 3
            assert len(set(seen.values())) == 2*d
            stats["trees with periods"] += 1


def observer():
    # Literal unrolling in (337)-(338), with J left as an opaque free
    # program and the recursion supplied by actual self-application.
    J, z, g, v, t = range(-1, -6, -1)
    left, right = K, lam(2, 0)

    def pair(u, w):
        return abs_on([t], app(t, u, w))

    d = abs_on([g, v], app(J, pair(app(g, g), v)))
    C = app(d, d)
    F = abs_on([v], pair(app(v, left), app(C, app(v, right))))
    a, b = app(z, left), app(z, right)
    state = z
    for n in range(9):
        # Form F(state), reduce a projection before entering C.
        state = beta(app(F, state), ())
        if n:
            for prefix in ((0, 0, 1), (0, 1, 1)):
                for path in ((), (0,), ()):
                    state = beta(state, prefix + path)
        state = beta(beta(state, (0, 1, 0)), (0, 1))
        b = app(J, pair(C, b))
        assert state == pair(a, b) and count(state, z) == 2
        stats["observers"] += 1

    # Finite chains with roots indexed before all the other elements.
    # W is computed from the index condition and also from distance.
    for n in range(1, 25):
        roots = [(i, i+1) for i in range(n)]
        zero = (-1, 0)
        others = [(i, j) for i in range(n) for j in range(1, i+1)]
        enum = roots + others + [zero]

        def advance(x, k):
            i, j = x
            return (i, j-k) if k < j else zero

        W = {advance(x, k) for i, x in enumerate(enum) for k in range(i, n+1)}
        assert W == {x for x in enum if advance(x, 1) == zero}
        raw = [x for x in enum if x not in W]
        assert len({advance(x, 1) for x in raw}) == len(raw)
        assert set(enum)-{advance(x, 1) for x in enum} == set(roots)
        for cutoff in range(n+1):
            active = [x for x in roots if advance(x, cutoff) in W]
            assert len(active) == min(n, cutoff+1)
            stats["cutoffs"] += 1
        for x in enum:
            first = next(k for k in range(n+1) if advance(x, k) in W)
            assert first == max(0, x[1]-1)
            stats["search ages"] += 1


def profile():
    # A tuple permutation and a clock. Compare least repeat from the
    # literal traversal with the partition test, then vary the labels.
    for n in range(1, 6):
        for pi in permutations(range(n)):
            for letters in product(range(2), repeat=n):
                for lag in range(3):
                    seen, x, t = {}, letters, 0
                    while (min(t, lag), x) not in seen:
                        seen[min(t, lag), x] = t
                        x = tuple(x[i] for i in pi)
                        t += 1
                    direct = (seen[lag, x], t-seen[lag, x])
                    pairs = tuple((3, i) for i in letters)
                    y, p = tuple(pairs[i] for i in pi), 1
                    while any(letters[i] != y[i][1] for i in range(n)):
                        y = tuple(y[i] for i in pi)
                        p += 1
                    assert direct == (lag, p)
                    assert all((4, j) not in y for j in letters)
                    stats["profile"] += 1
    # Equivariance need not give both values on the pointwise fixed tuples.
    assert {i ^ j for i, j in product(range(2), repeat=2)} == {0, 1}
    assert {i ^ i for i in range(2)} == {0}


if __name__ == "__main__":
    nested_calls()
    asymmetric()
    truth_tables()
    rows()
    same_tree()
    observer()
    profile()
    print(dict(sorted(stats.items())))
