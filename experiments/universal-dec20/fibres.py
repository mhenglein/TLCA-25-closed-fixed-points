"""One-state probe and binder controls, §§212–215.

No numerical list classifier is implemented. For the one-binder checks
preserve the complete tuple in place of its classifier value. Use a neutral
letter for alpha in the normalization runs, and literal Ω I for head tests.
Failure within any fuel limit is UNKNOWN.
"""
from collections import Counter
from itertools import product

from argument_row import cells
from cuts import I, O, app, lam
from exact_tables import delay
from inert_row import pending, tests as stops
from omega_row import K, LIT
from recurrent import pack
from replay import shift
from selector_tables import letter, state
from state_calls import Calls, leaf

tests = Counter()


def apply(f, args):
    t = f
    for a in args:
        t = t, a
    return t


def iterate(u, n, alpha):
    for _ in range(n):
        u = app(u, u, alpha)
    return u


def norm(t):
    return Calls().reify(leaf(t))


def box(t, m):
    return lam(m, apply(shift(t, m), reversed(range(m))))


def intervals(s, path=()):
    for j in range(s):
        pos = path+(j,)
        yield pos
        yield from intervals(j, pos)


def pattern(s, widths, alpha, path=()):
    t = 0  # open z
    for i in range(s):
        t = app(t, pattern(i, widths, alpha, path+(i,)), alpha)
    return box(t, widths.get(path, 0))


def probe(n, p, header):
    data = pack(*reversed(range(2*n)))
    if header:
        # Keep the actual pending α, tuple inside a triple, and both Ωs.
        triple = pack(I, data, I)
        data = state(I, K, (O, cells(-2, letter(LIT, triple))))
    t = lam(2*p+2+2*n, data)
    return (app(0, t, *([I]*p), 0),)


def head_checks():
    for p in range(5):
        n = p+2
        w = probe(n, p, True)
        for m in range(p+1):
            t = iterate(app(w, box(w, m), LIT), n-1, LIT)
            mach = Calls()
            h, args = mach.wh(leaf(t), (leaf(-1),))
            assert h == -1 and len(args) == 5
            field, fresh = pending(mach, args[2], 2)
            assert mach.reify(fresh) == -1
            tail, lab = pending(mach, field, 2)
            assert mach.reify(tail) == -2
            h, cs = mach.wh(lab, tuple(map(leaf, range(-3, -8, -1))))
            assert h == -3 and len(cs) == 4
            h, triple = mach.wh(cs[0], (leaf(-9),))
            assert h == -9 and len(triple) == 3
            h, data = mach.wh(triple[1], (leaf(-10),))
            assert h == -10 and len(data) == 2*n
            # At one rigid argument a second binder is visible exactly
            # when m is greater than one. Literal alpha always stutters.
            h, _ = mach.wh(data[0], (leaf(-11),))
            assert h == ("binder" if m > 1 else -11)
            for x in data[1::2]:
                a, = pending(mach, x, 1)
                assert mach.reify(a) == I
            tests["literal"] += 1


def trials(s, ps):
    if s <= 3:
        for ws in product((0, 1), repeat=len(ps)):
            yield dict(zip(ps, ws, strict=True))
    for j, p in enumerate(ps):
        for m in (2, 3):
            values = {q: (k+j) % 2 for k, q in enumerate(ps)}
            values[p] = m
            yield values


def compare(s):
    alpha = -1
    paths = list(intervals(s))
    assert len(paths) == 2**s-1
    # n=s+2 suffices for at least five remaining binders in these
    # calls. The general proof uses the looser n>s+p.
    n = s+2
    w = probe(n, 3, False)
    expected = norm(iterate(w, n, alpha))
    for wr in trials(s, paths):
        t = (pattern(s, wr, alpha),)
        fail = {q[-1] for q, m in wr.items() if m >= 2}
        missed = set()
        z = w
        for i in range(s):
            got = norm(iterate((t, z), n-s+i, alpha))
            if got != expected:
                missed.add(i)
            z = delay(z)
        assert missed == fail, (s, wr, fail, missed)
        tests["excess" if fail else "keep"] += 1
        tests["shifts"] += s


def delays():
    # Pop k operands on L^n Y. Even lengths preserve the remaining
    # delays. Odd lengths force Y α after one more update per delay.
    y = state(I, K, O)
    z = y
    for n in range(1, 10):
        z = delay(z)
        for k in range(2*n):
            t = apply(z, (O,)*k)
            d = n-k//2
            a = iterate(t, d, LIT)
            if k % 2:
                m = Calls()
                operands = pending(m, leaf(a), 6)
                assert m.reify(operands[0]) == I
                tests["odd"] += 1
            else:
                h, fields = Calls().wh(leaf(a), (leaf(-1),))
                assert h == -1 and len(fields) == 5
                prev = iterate(t, d-1, LIT)
                h, _ = Calls().wh(leaf(prev), (leaf(-1),))
                assert h == "binder"
                tests["even"] += 1


def main():
    delays()
    head_checks()
    for s in range(1, 5):
        compare(s)
    tests.update(stops)
    print(dict(sorted(tests.items())))


if __name__ == "__main__":
    main()
