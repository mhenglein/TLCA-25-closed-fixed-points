"""Checks for §§96–98, ordinary untyped beta and two opaque constants.

A word is counted only when all its events have explicit charge proofs.
These bounded controls use no beta inequality oracle. Python 3.12.
"""
from collections import Counter
from itertools import product

from cuts import D, I, O, app, lam, redexes
from field_cycle import bind, pack, pi
from replay import at, graft, nodes
from zero_power import K, beta, fill, normal, power, spine, stats

G, X, MARK, Y, LETTER, END, Z, BINDER = range(-1, -9, -1)
half = bind(BINDER, app(O, app(BINDER, BINDER)))
A = app(half, half)
counts = Counter()


def pair(t):
    return pack(t, I)


def lift_op(f):
    return bind(BINDER, pair(app(f, app(BINDER, K))))


def read(t, lifted):
    if isinstance(t, int):
        if lifted:
            return {G: lift_op(LETTER), X: pair(END), Y: END}.get(t, t)
        return {G: O, X: A, Y: app(A, K)}.get(t, t)
    if t[0] == MARK and len(t) == 2:
        if lifted:
            return app(LETTER, app(read(t[1], True), K))
        return app(A, K)
    return tuple(read(c, lifted) for c in t)


def charge(t):
    # Certificates for exactly the comparisons in this experiment.
    p = read(t, False)
    for _ in range(80):
        q = p
        while isinstance(q, tuple) and len(q) == 2 and q[0] == O:
            q = q[1]
        if q == A:
            return 0
        p = q  # remove matching initial Omegas by cancellation
        if isinstance(p, tuple) and len(p) == 1:
            return 1
        u, args = spine(p)
        if (u == half and len(args) >= 2 and args[0] == half or
                u == D and len(args) >= 3 and args[0] == D):
            return 1
        if len(args) == 0 or isinstance(u, int):
            break
        p = beta(p, (0,)*(len(args)-1))
    raise RuntimeError("UNKNOWN: no charge certificate")


def observe(t):
    # beta reduction is performed on the symbolic inputs before any
    # presentation steps at a demanded head. Keep issued fields opaque.
    seen = set()
    word = []
    for _ in range(200):
        if t in seen:
            return "cycle"
        seen.add(t)
        u, args = spine(t)
        if u == G and args:
            t = app(pair(app(MARK, args[0])), *args[1:])
        elif u == X:
            t = app(pair(Y), *args)
        elif u == MARK and len(args) == 1:
            word.append(charge(args[0]))
            t = app(args[0], K)
        elif u == Y and not args:
            return tuple(word)
        elif isinstance(u, tuple) and len(u) == 1 and args:
            t = beta(t, (0,)*(len(args)-1))
        else:
            return "wrong shape"
    raise RuntimeError("UNKNOWN: path budget")


def check_open(t, w):
    assert normal(read(t, True)) == power(LETTER, len(w), END)
    counts["ordinary normal forms"] += 1


def half_choice(u):
    return bind(BINDER, app(u, app(BINDER, BINDER)))


def alterations(t):
    for p in nodes(t):
        a = at(t, p)
        if a == X:
            yield "unroll", graft(t, p, app(G, X))
            for u, v in product((G, O), repeat=2):
                yield "crossing", graft(t, p, app(half_choice(u), half_choice(v)))
        if a == G:
            yield "literal", graft(t, p, O)
        if a == Y:
            yield "terminal", graft(t, p, app(MARK, X))
    for p in redexes(t):
        yield "beta", beta(t, p)


def check(t, expected):
    counts["sources"] += 1
    w = observe(t)
    assert w == expected
    check_open(t, w)
    for kind, q in alterations(t):
        u = observe(q)
        counts[kind] += 1
        if kind in ("crossing", "literal"):
            assert read(q, False) == read(t, False)
            if u == "cycle":
                counts[kind+" hidden"] += 1
                continue
            assert u == w
            counts[kind+" compared"] += 1
        else:
            if kind == "beta":
                assert u == w
            else:
                assert sum(u) == sum(w)
                counts["new free steps"] += len(u)-len(w)
        check_open(q, u)


def axis(head, t):
    return app(head, pair(t), K)


def trials():
    assert beta(A, ()) == app(O, A)
    for s in range(5):
        for n in range(5):
            for source in (X, app(I, X), app(K, X, O)):
                start = app(power(G, s, source), K)
                w = start
                for _ in range(n):
                    w = axis(G, w)
                check(w, (1,)*n+(0,)*s)
                # Redundant neutral data, and a mixed d d with ignored field.
                check(app(K, w, app(G, X)), (1,)*n+(0,)*s)
                use = bind(Z, bind(BINDER, w))
                check(app(X, use), (1,)*n+(0,)*s)
    # A head computed by a previous pair's first field. The raw
    # placeholder has to be substituted even in a later charge.
    emit = bind(Z, bind(BINDER, axis(G, Z)))
    for n in range(4):
        check(app(power(G, n, X), emit), (1,)+(0,)*n)
    drop = bind(Z, bind(BINDER, app(G, app(K, X, Z), K)))
    for n in range(4):
        check(app(power(G, n, X), drop), (0,))
    check(Y, ())
    check(app(MARK, X), (0,))
    check(app(MARK, pair(Y)), (1,))
    # Literal arms of the inverse. The projected term agrees at the two
    # sample lifts. Its raw replacement has a positive score at each step.
    h = bind(Z, axis(G, Z))
    for j in range(6):
        check(power(h, j, app(X, K)), (1,)*j)
    for f, x in ((O, A), (D, I)):
        op = lift_op(f)
        assert beta(app(op, pair(x)), ()) == pair(app(f, app(pair(x), K)))
        concrete = fill(h, G, op)
        # Head steps alone reach f z at the fresh input after the
        # selected projected argument is spent, without touching f.
        t = app(concrete, Z)
        for p in [(), (0,), (), (0,), ()]:
            t = beta(t, p)
        assert t == app(f, app(pair(Z), K))
        for p in [(1,), (1, 0), (1,)]:
            t = beta(t, p)
        assert t == app(f, Z)
        y = app(pair(x), K)
        for p in [(), (0,), ()]:
            y = beta(y, p)
        assert y == x
        assert (beta(x, ()) == app(f, x) if f == O
                else normal(app(f, x)) == x)
        counts["lifted pairs"] += 1
    assert observe(app(G, X, K)) == (0,)
    assert observe(app(G, pair(app(X, K)), K)) == (1,)
    # Terminal versus repeated or dead first field in a mismatched pair.
    for u, v in product((G, O), repeat=2):
        block = app(half_choice(u), half_choice(v))
        assert observe(app(block, K)) == "cycle"
        assert observe(app(block, pi(2, 1))) == (
            "wrong shape" if u == G else "cycle")
    for name in ("crossing hidden", "crossing compared", "literal hidden",
                 "literal compared", "new free steps", "terminal", "beta"):
        assert counts[name] > 0


if __name__ == "__main__":
    trials()
    print(dict(sorted(counts.items())), dict(stats))
