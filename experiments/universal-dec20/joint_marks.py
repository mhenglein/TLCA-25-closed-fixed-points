"""Small beta checks for §§59–63.  Run from this directory on Python 3.12.

Indices are de Bruijn, negative names are free. Search caps mean UNKNOWN.
The printer check leaves the list body opaque. It checks the exact stops
and unrolling, not C021, the strict argument or the infinite count.
"""
from collections import Counter
from random import Random

from charges import wrap
from cuts import redexes, visits
from field_cycle import bind, pack, pi
from replay import at, nodes, step
from zero_power import I, K, O, app, beta, fill, lam, spine, stats

P, U, V, J, Y = range(-1, -6, -1)
A = lam(2, app(1, 0))
D = lam(1, app(0, 0, app(0, 0)))
X = app(D, D)
F = bind(Y, app(X, Y))
totals = Counter()


def guard(m):
    if isinstance(m, int):
        return m
    if len(m) == 1:
        return (guard(m[0]),)
    return app(J, guard(m[0]), guard(m[1]))


def restore_script(m, path=()):
    if isinstance(m, int):
        return
    if len(m) == 1:
        yield from restore_script(m[0], path+(0,))
    else:
        yield from restore_script(m[0], path+(0, 1))
        yield from restore_script(m[1], path+(1,))
        yield path+(0,)
        yield path


def prepare(m):
    b = app(bind(U, app(U, m)), I)
    e = bind(J, guard(b))
    n = 1 + sum(isinstance(s := at(b, p), tuple) and len(s) == 1
                for p in nodes(b))
    pad = [I]*n
    d = lam(3, app(2, I, I, I, app(1, *pad), app(0, *pad)))
    v = bind(U, app(e, app(U, A)))
    t = app(bind(V, app(V, d, *pad, V)), v, I)
    # Check actual restoration, stopping before any contraction in m.
    u = beta(app(e, A), ())
    for pos in restore_script(b):
        u = beta(u, pos)
    assert u == b and beta(beta(b, ()), ()) == m
    # Independent stack machine with closures. Stop at the final I.
    seen = set()
    for event in visits(t, 10000):
        if event.pos == (1,):
            break
        seen.add(event.pos)
    else:
        raise AssertionError("UNKNOWN: traversal cap")
    assert seen == set(nodes(t)) - {(1,), (1, 0)}
    return t, e


def reduce_at(t, pos, audit):
    if audit:
        return beta(t, pos)
    totals["direct"] += 1
    return step(t, pos)


def head_stop(t, e, audit):
    for _ in range(1000):
        if t == app(e, A):
            return t, "return"
        if t == app(e, app(I, A)):
            t = reduce_at(t, (1,), audit)
            continue
        h, args = spine(t)
        if h == P:
            assert args
            return t, "mark"
        if not args:
            assert isinstance(h, tuple) and len(h) == 1
            return t, "binder"
        t = reduce_at(t, (0,)*(len(args)-1), audit)
    raise AssertionError("UNKNOWN: head cap")


def normal_case(t):
    for _ in range(2000):
        pos = next(redexes(t), None)
        if pos is None:
            assert spine(t)[0] == P
            for w in (O, app(O, O)):
                v = fill(t, P, w)
                assert all(at(v, p) == O for p in redexes(v))
            return
        t = reduce_at(t, pos, False)
    raise AssertionError("UNKNOWN: normalisation cap")


def classify(t, e, audit):
    depth = 0
    first = None
    for _ in range(100):
        t, end = head_stop(t, e, audit)
        if end != "mark":
            if first is None:
                assert end == "return"
                return "unchanged"
            totals["D_"+end] += 1
            totals["max_depth"] = max(depth, totals["max_depth"])
            if first == "word":
                assert end == "return"
            return first
        _, args = spine(t)
        if first is None:
            for i, w in enumerate((O, app(O, O))):
                v = fill(t, P, w)
                for _ in range(len(args)+i):
                    v = v[0]
                assert v == O
            first = "word"
        if first == "word" and len(args) > 1:
            first = "normal"
            normal_case(t)
        t = args[-1]
        depth += 1
    raise AssertionError("UNKNOWN: final operand cap")


def marking_tests():
    rng = Random(607)
    for label, m in (("I", I), ("K", K), ("O", O), ("X", X),
                     ("F", F), ("K O", app(K, O))):
        t, e = prepare(m)
        assert classify(t, e, True) == "unchanged"
        sites = list(nodes(t))
        samples = [(s,) for s in sites] + [
            tuple(rng.choices(sites, k=rng.randint(2, 6))) for _ in range(48)]
        for k in range(2, 7):
            samples.append(((),)*k)
        counts = Counter()
        for n, sample in enumerate(samples):
            outcome = classify(wrap(t, Counter(sample)), e, n % 41 == 0)
            counts[outcome] += 1
            assert outcome != "unchanged"
            assert (outcome == "word") == (set(sample) == {()})
        assert counts["word"] and counts["normal"]
        totals["single"] += len(sites)
        totals["multiple"] += len(samples)-len(sites)
        totals.update(counts)
        print(label, len(sites), dict(counts))
    # A mark in a discarded argument can be dormant before preparation.
    assert beta(app(bind(U, I), app(P, O)), ()) == I
    # Positive §59.3. The left sibling can erase y with two arguments.
    x = wrap(X, Counter({(0, 0, 0): 1, (1, 0, 0): 1}))
    g = bind(Y, app(P, x, Y))
    assert beta(x, ()) == beta(app(g, x), ()) == app(P, x, x)
    assert beta(X, ()) == app(X, X)
    assert beta(app(bind(Y, app(X, Y)), X), ()) == app(X, X)
    assert beta(beta(fill(app(P, x, Y), P, app(K, I)), (0, 0)), (0,)) == app(I, Y)
    # The previous one-place constant did not erase y.
    assert beta(beta(fill(app(P, x, Y), P, lam(2, I)), (0,)), ()) == I
    # Identity exception: unmarked I fixes every marking at both probes.
    for w in (O, app(O, O)):
        assert beta(app(I, app(w, X)), ()) == app(w, X)


def printer():
    # §63. Use the actual R, Theta, two successors and final argument.
    # Stand-ins for the unused code P and J bodies keep all insertions visible.
    T, B, H, A0, A1 = range(-11, -16, -1)

    def label(x):
        return bind(A0, x)

    def z(e, x):
        return app(O, bind(A1, app(A1, e, label(x))))

    def alternatives(e, t):
        p = app(P, t)
        return pack(p, app(p, z(e, I))), label(I), pack(I, z(e, p)), label(p)

    rotation = lam(5, app(4, 2, 1, 0, 3))
    half = lam(2, app(0, app(1, 1, 0)))
    alts = [bind(B, body) for body in alternatives(H, B)]
    select = app(T, rotation, pi(4, 0), *alts, T)
    e = app(half, half, bind(H, bind(T, select)))
    succ = lam(3, app(1, app(2, 1, 0)))
    two = lam(3, app(1, app(1, app(2, 1, 0))))
    raw = lam(2, 0)
    for i in range(24):
        t = app(succ, raw) if i % 2 else raw
        u = app(e, t)
        for _ in range(1000):
            h, args = spine(u)
            if not args:
                break
            assert isinstance(h, tuple) and u[1] == t
            totals["pre_binder"] += 1
            u = beta(u, (0,)*(len(args)-1))
        else:
            raise AssertionError("UNKNOWN: printer stop")
        assert u == alternatives(e, t)[i % 4]
        totals["binders"] += 1
        if i % 2:
            raw = app(two, raw)


if __name__ == "__main__":
    marking_tests()
    printer()
    print(dict(sorted(totals.items())), "audited", stats["beta"])
