"""Controls for §§31–34. A negative name is free. Python 3.12, one worker.

The literal forest tests use sample normal prints, not a universal decoder.
A fuel stop is UNKNOWN. No computation here decides arbitrary equivalence.
"""
from itertools import permutations, product

from cuts import classify, redexes, terms
from replay import at, nodes
from zero_power import (I, K, O, app, beta, fill, lam, normal, power,
                        spine, stats, truncate)

Z, W = -20, -21
D = lam(2, app(1, 1, 0))
R = app(D, D)


def expand(d, f):
    return lam(d, app(f, *reversed(range(d))))


def probe(d, i):
    return expand(d, app(Z, lam(i, I)))


def single_return():
    """Unary output with two unary inputs. Z stands for the rigid Ω."""
    p, q = probe(1, 0), probe(1, 1)
    x, y = -2, -3
    a, b = expand(1, -10), expand(1, -11)
    for n in range(1, 8):
        for term in terms(n, 4):
            g = truncate(lam(1, term))
            assert not any(t < -3 for z in nodes(g)
                           if isinstance(t := at(g, z), int))
            g = fill(g, -1, Z)
            stats["programs"] += 1
            try:
                first = normal(fill(fill(g, x, p), y, q), 50)
                if first not in (p, q):
                    continue
                # Test that Ω really does introduce no other contraction here.
                closed = fill(first, Z, O)
                assert all(at(closed, v) == O for v in redexes(closed))
                second = normal(fill(fill(g, x, a), y, b), 50)
            except RuntimeError:
                stats["programs_UNKNOWN"] += 1
                continue
            assert second == first or second == (a if first == p else b)
            stats["frozen" if second == first else "copy"] += 1
    assert stats["copy"] and stats["frozen"]
    # The source tags are needed. Repeating one lets a projection through.
    dup = lambda u, v: (u, u)
    assert dup(p, p) == (p, p) and dup(q, q) == (q, q)
    assert dup(p, q) != (p, q)
    # A missing final argument also loses information.
    change = lambda f: normal(lam(2, app(f, 1, I)))
    for v in (lam(2, app(Z, I, 1)), lam(2, I)):
        assert change(v) == v
    assert change(lam(2, 0)) != lam(2, 0)


def actions():
    for ds in ((), (0,), (0, 1, 2, 2), (2, 2, 2), (3, 3)):
        indices = range(len(ds))
        syms = tuple(expand(d, -2-i) for i, d in enumerate(ds))
        probes = tuple(probe(d, i) for i, d in enumerate(ds))
        identity = tuple(lam(d, I) for d in ds)
        diagonal = tuple(lam(d, W) for d in ds)
        for tau in permutations(indices):
            if any(ds[i] != ds[tau[i]] for i in indices):
                continue
            for sig in product(*(permutations(reversed(range(d))) for d in ds)):
                def act(fs):
                    return tuple(normal(lam(ds[i], app(fs[tau[i]], *sig[i])))
                                 for i in indices)

                assert act(diagonal) == diagonal and act(identity) == identity
                f, g = syms, probes
                for k in range(1, 25):
                    f, g = act(f), act(g)
                    assert (f == syms) == (g == probes)
                    if f == syms:
                        break
                else:
                    raise RuntimeError("UNKNOWN: permutation order")
                # A fixed tuple with nonconstant dependence on the arguments
                # for each orbit. Self-permutations may erase that dependence.
                seed = []
                for i, d in enumerate(ds):
                    j, args = i, tuple(reversed(range(d)))
                    cycle = []
                    for _ in range(k):
                        cycle.append((j, args))
                        args = tuple(args[d-1-u] for u in sig[j])
                        j = tau[j]
                    j, args = min(cycle)
                    # Use the least orbit index. Keep only arguments whose
                    # positions agree on every visit to that index.
                    keep = [v for l, v in enumerate(args) if all(
                        tag != j or a[l] == v for tag, a in cycle)]
                    seed.append(lam(d, app(-2-j, *keep)))
                seed = tuple(seed)
                assert act(seed) == seed
                path = tuple(normal(lam(d, app(Z, app(seed[i],
                    *reversed(range(d)))))) for i, d in enumerate(ds))
                assert act(path) == path
                for t, expected in ((I, seed), (app(K, W), diagonal)):
                    assert tuple(normal(fill(v, Z, t)) for v in path) == expected
                stats["actions"] += 1
                stats["order_"+str(k)] += 1
    # The square example with one proper two-cycle.
    swap = lam(3, app(2, 0, 1))
    assert normal(app(swap, K)) == lam(2, 0)
    assert normal(power(swap, 2, K)) == K
    assert normal(app(swap, lam(2, W))) == lam(2, W)


def descent(z, h, d):
    """One extra exterior right edge is outside every input path."""
    for p in nodes(z):
        if at(z, p) != Z:
            continue
        assert p[-d:] == (0,)*d
        head, args = spine(at(z, p[:-d]))
        assert head == Z and len(args) == d
        if all(isinstance(a, int) for a in args):
            assert p.count(1) >= h+1
            stats["bare"] += 1
        elif p.count(1) < h+1:
            stats["lost_ancestors"] += 1
            # Record how often the caller supplies a literal abstraction.
            stats["literal_binder"] += any(
                isinstance(a, tuple) and len(a) == 1 for a in args)
        stats["nested"] += any(p[l] == 1 and spine(at(z, p[:l]))[0] == Z
                               for l in range(len(p)))


def depths():
    for h in range(1, 4):
        for d in sorted({1, h}):
            t = app(Z, *reversed(range(d)))
            for i in range(h):
                t = app(i % d, t)
            source = lam(d, t)
            samples = [app(source, *([I]*d)), app(source, source),
                       app(source, source, source), app(source, app(I, W))]
            for n in range(1, 7):
                for b in terms(n, 2):
                    context = truncate(b)
                    if any(at(context, p) == -1 for p in nodes(context)):
                        samples.append(fill(context, -1, source))
            seen = set()
            todo = {app(W, u) for u in samples}
            for k in range(6):
                fresh = todo - seen
                seen.update(fresh)
                todo = set()
                for u in fresh:
                    descent(u, h, d)
                    ps = list(redexes(u))
                    if k == 5:
                        stats["prefix_UNKNOWN"] += bool(ps)
                        continue
                    for p in ps:
                        todo.add(beta(u, p))
                        stats["edge_steps"] += 1
            stats["depth_nodes"] += len(seen)
    assert stats["bare"] and stats["lost_ancestors"]


def literal_forest():
    """The two head expansions and terminal spines, with one back slot."""
    def suc(t):
        return lam(2, app(1, app(t+2, 1, 0)))

    def num(i):
        a = 0
        for _ in range(i):
            a = app(1, a)
        return lam(2, a)

    f, g, t, y, z, a = 4, 3, 2, 1, 0, 5
    front = app(t, I, I, I)
    tail = app(f, f, g, suc(t), y, app(g, f, g, suc(t)))
    f0 = lam(5, app(f, f, g, t, app(a, front), app(tail, z)))
    f, g, t, a = 2, 1, 0, 3
    b = app(f, f, g, suc(t), app(a, I), app(g, f, g, suc(t)))
    g0 = lam(3, app(b, app(g, f, g, t)))
    assert not list(redexes(f0)) and not list(redexes(g0))

    def H(i, data, tail):
        return app(f0, f0, g0, num(i), app(0, data), tail)

    def G(i):
        return app(g0, f0, g0, num(i))

    def B(i, data):
        return H(i, data, G(i))

    def head(body, n):
        q = lam(1, body)
        for i in reversed(range(n)):
            q = beta(q, (0,)+(0,)*i)
        return q[0]

    def indices(t, i):
        # Replace only syntactic successors at the actual numeral.
        if t == lam(2, app(1, app(num(i), 1, 0))):
            return normal(t)
        return t if isinstance(t, int) else tuple(indices(c, i) for c in t)

    for i in range(4):
        nxt = app(num(i), I, I, I)
        old = app(lam(1, I), K)
        h = indices(head(B(i, old), 5), i)
        g = indices(head(G(i), 3), i)
        assert h == H(i, nxt, app(B(i+1, old), G(i)))
        assert g == app(B(i+1, I), G(i))
        # Check the opposite expansion of the same link.
        assert indices(head(B(i, I), 5), i) == H(i, nxt, g)
        stats["forest_links"] += 1
        # The spines outside the payloads cannot contain Ω or D D.
        for sample in (G(i), h, g):
            assert not any(at(sample, q) in (O, R) for q in nodes(sample))
    return lam(1, B(0, I))


def packet(tag, args, j, n=0):
    r = R
    for _ in range(n):
        r = lam(1, app(r, 0))
    return app(r, lam(1, app(0, tag, *args, j)))


def packets():
    j = literal_forest()
    strict = lam(1, app(0, lam(1, 1)))
    local = lam(2, app(0, app(1, I)))
    for tag in (I, K, D):
        a = lam(1, app(0, packet(tag, (1,), j)))
        assert classify(strict, a, [], [(), (), ()])[0] == 1
        # The caller may also supply a binder, losing the old edge.
        b = lam(1, app(0, packet(tag, (), j)))
        assert classify(local, b, [], [(), (0, 1), (0, 1)])[0] == 0
        stats["classifier_pairs"] += 2
        for n, args in product(range(5), ((), (W,), (app(I, W), Z))):
            # One step, even under the data binder. Use this actual list;
            # the permitted list steps are read separately from j.
            t = packet(tag, args, j, n)
            possible = {packet(tag, args, j, n+1)}
            if n:
                possible.add(packet(tag, args, j, n-1))
            for k, arg in enumerate(args):
                for p in redexes(arg):
                    new = args[:k]+(beta(arg, p),)+args[k+1:]
                    possible.add(packet(tag, new, j, n))
            for p in redexes(j):
                possible.add(packet(tag, args, beta(j, p), n))
            actual = {beta(t, p) for p in redexes(t)}
            assert actual == possible
            stats["packet_cases"] += 1
            stats["packet_paths"] += len(list(redexes(t)))
            for _ in range(n):
                t = beta(t, ())
            assert t == packet(tag, args, j)


if __name__ == "__main__":
    packets()
    single_return()
    actions()
    depths()
    print(dict(sorted(stats.items())))
