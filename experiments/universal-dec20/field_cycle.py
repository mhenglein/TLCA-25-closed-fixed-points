"""Finite checks for §§41–44. Python 3.12, no search for a fixed count.

For directed beta checks J has a spare unary variable as its body head.
No kernel property of the actual list is checked by those reductions.
For the abstract checks 0 stands for k and 1 stands for non-k.
"""
from itertools import product

from cuts import redexes
from zero_power import I, K, O, app, beta, fill, lam, spine, stats

V = app(O, O)
FR, ROOT, ARG, VAR = -1, -2, -3, -4


def bind(name, t):
    def replace(x, level):
        if isinstance(x, int):
            return level if x == name else x
        return tuple(replace(c, level+(len(x) == 1)) for c in x)
    return lam(1, replace(t, 0))


def pack(*args):
    return bind(-100, app(-100, *args))


def pi(m, i):
    return lam(m, m-1-i)


def wrap(x):
    return app(O, app(O, x))


def h(p):
    return bind(VAR, pack(pack(pack(p, VAR))))


def field(d, g):
    return bind(-101, app(O, app(-101, d, g)))


def second(x):
    return lam(2, app(0, x))


def d(z, m, i):
    return app(z, pi(m, i), K)


def weak(t, limit=80):
    for _ in range(limit):
        head, args = spine(t)
        if t == O or (args and t[0] == O) or isinstance(head, int) or not args:
            return t
        t = beta(t, (0,)*(len(args)-1))
    raise RuntimeError("UNKNOWN: prefix cap")


def actual():
    # Two calls to the packed operator on one unexamined tail.
    for m in range(2, 6):
        g = bind(ROOT, pack(*(field(
            app(ROOT, pi(m, (i+1) % m), second(d(ROOT, m, i))),
            h(d(ROOT, m, i))) for i in range(m))))
        for i in range(m):
            z1 = app(g, ARG)
            t = d(app(g, z1), m, i)
            outer = weak(t)
            a, b = d(ARG, m, (i+1) % m), d(z1, m, i)
            want = app(z1, pi(m, (i+1) % m), second(b))
            assert outer == app(O, app(K, want, h(b)))
            assert outer != app(O, want)  # selector only fires inside Ω
            inner = weak(outer[1])
            assert inner == app(O, app(second(b),
                app(ARG, pi(m, (i+2) % m), second(a)), h(a)))
            assert inner != app(O, app(h(a), b))
            assert weak(inner[1]) == pack(pack(pack(a, b)))
            stats["two_updates"] += 1
        # The projections of every input to a synchronized row.
        for i in range(m):
            row = [K]*m
            row[i] = field(ARG, FR)
            assert weak(d(pack(*row), m, i))[0] == O
            assert weak(weak(d(pack(*row), m, i))[1]) == ARG
            cell = weak(app(pack(*row), pi(m, i), second(VAR)))
            assert cell[0] == O and weak(cell[1]) == app(FR, VAR)
            stats["projections"] += 1
    for r in range(1, 7):
        rotate = bind(ROOT, pack(*(app(ROOT, pi(r, (i+1) % r))
                                   for i in range(r))))
        names = [-10-i for i in range(r)]
        word = pack(*names)
        for _ in range(r):
            word = app(rotate, word)
            for _ in range(100):
                p = next(redexes(word), None)
                if p is None:
                    break
                word = beta(word, p)
            else:
                raise RuntimeError("UNKNOWN: rotation cap")
            names = names[1:]+names[:1]
            assert word == pack(*names)
            stats["rotations"] += 1
    # All possible readings of the three rigid heads. One probe alone
    # admits the literal constant template.
    for a, b, c in product((FR, O), repeat=3):
        t = app(a, app(b, app(c, ARG)))
        assert fill(t, FR, O) == wrap(app(O, ARG))
        assert (fill(t, FR, V) == wrap(app(V, ARG))) == (
            (a, b, c) == (O, O, FR))
        stats["head_tests"] += 1


def labels():
    # Check the two D_A stops with shifts left uninterpreted and arbitrary
    # label syntax. C is the extra tuple binder even when J itself binds.
    shift = -20
    def value(a, label):
        return wrap(pack(app(a, a, label)))

    def first(a, label):
        return value(a, app(shift, app(shift, label)))

    for mode in (None, I, O, app(K, I)):
        a = bind(ROOT, bind(ARG, first(ROOT, ARG) if mode is None else mode))
        da = bind(ROOT, bind(ARG, pack(pack(app(a, ROOT, ARG),
            value(ROOT, app(shift, ARG))))))
        for label in (FR, K, O, V, app(I, K), pack(I, I)):
            call = app(da, da, label)
            actual = beta(beta(call, (0,)), ())
            second_arg = value(da, app(shift, label))
            assert actual == pack(pack(app(a, da, label), second_arg))
            fst = beta(beta(app(a, da, label), (0,)), ())
            assert fst == (first(da, label) if mode is None else mode)
            wrapped = beta(app(h(fst), second_arg), ())
            assert wrapped == pack(pack(pack(fst, second_arg)))
            stats["label_calls"] += 1


def next_row(old, active, size):
    def update(i):
        x, _ = old[i]
        _, tag = old[(i+1) % size]
        return x & tag, x
    return tuple(update(i) if active[i] else old[i] for i in range(size))


def boundaries():
    # Outside fields all have nonzero parameters. This gives the most
    # freedom for a nonzero at the first step. Also test all zero outside.
    for m in range(2, 7):
        for active in product((0, 1), repeat=m):
            if not any(active) or all(active):
                continue
            indices = [i for i in range(m) if active[i]]
            dist = {}
            for i in indices:
                d0 = 0
                while active[(i+d0+1) % m]:
                    d0 += 1
                dist[i] = d0
            L = max(dist.values())+1
            for ext in (0, 1):
                def run(x):
                    for t in range(2*L):
                        if not any(any(x[i]) for i in indices):
                            return t
                        x = next_row(x, active, m)
                    raise AssertionError("bound failure")

                sharp, preliminary = 0, 0
                options = [[(ext, ext)] if i not in indices else
                           list(product((0,) if not dist[i] else (0, 1),
                                        (0, 1))) for i in range(m)]
                for x in product(*options):
                    t = run(x)
                    preliminary = max(t, preliminary)
                    stats["initial"] += 1
                    if any(dist[i] == 1 and x[i][0] and x[(i+1) % m][1]
                           for i in indices):
                        stats["extra_cut"] += 1
                        continue
                    sharp = max(t, sharp)
                    stats["improved"] += 1
                assert preliminary == 2*L-1
                assert sharp == max(1, 2*L-2)
                # Explicit starting fields in the sharpness argument.
                ex = tuple((ext, ext) if i not in indices else
                           ((1, 1) if dist[i] else (0, int(L == 1)))
                           for i in range(m))
                assert run(ex) == sharp
                stats["block_tests"] += 1


def cancellation():
    # Distinct ordered pairs outside the absorbing cross have distinct
    # nonzero outputs. Check the one-step cancellation and its failure if
    # the x argument is allowed to be zero on only one side.
    def op(x, y):
        return (x, y) if x and y else 0
    for x, y, u, v in product(range(5), repeat=4):
        if op(x, y) != op(u, v):
            continue
        if x and u:
            assert y == v
            stats["cancelled"] += 1
        elif y != v:
            stats["unequal"] += 1
    assert stats["unequal"] > 0


if __name__ == "__main__":
    actual()
    labels()
    cancellation()
    boundaries()
    for key in sorted(stats):
        print(key, stats[key])
