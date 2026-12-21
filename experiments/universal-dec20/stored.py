"""One-state transfer checks for §§216–217. Failure is UNKNOWN.

The first check uses the real two SKI traversals with a constant stand-in
for the classifier. The countdown checks keep the word operation symbolic.
The last check is a separate model of the singleton instruction.
"""
from collections import Counter
from itertools import product

from argument_row import ALL, cells
from cuts import D, I, O, app, lam
from exact_tables import delay
from fibres import iterate
from inert_row import pending, tests as stops
from omega_row import K, LIT, R
from recurrent import pack, pi
from replay import shift
from selector_tables import header, letter, state
from self_row import A, code, ski
from state_calls import Calls, leaf

tests = Counter()
KAP = letter(LIT, (ALL, I))


def drop(n, v):
    return lam(n, shift(v, n))


def delayed(b, t):
    for _ in range(b):
        t = delay(t)
    return t


def store(p, x, w, flags, wrong=False):
    data = pack(x, w, *flags)
    carrier = w if wrong else cells(w, KAP)
    rho = (app(0, shift(drop(4, carrier), 1), I, I, I, shift(drop(4, data), 1)),)
    return (app(0, A, p, I, shift(rho, 1), K),)


def read(t, d):
    default = pack(I, (t, KAP), *[K]*d)
    return app(t, pi(5, 3), pi(5, 4), I, I, default, I)


def norm(t):
    return Calls().reify(leaf(t))


def traversals():
    b = letter(0, (ALL, pack(1, (2, KAP))))
    h = lam(8, state(4, 1, (O, cells((2, KAP), b))))
    p = code((ski(h), "I"))
    for wrong, depth in product((False, True), range(4)):
        w = -2
        t = delayed(depth, store(p, O, w, (D, O), wrong))
        out = iterate(t, depth+1, LIT)
        m = Calls()
        head, args = m.wh(leaf(out), (leaf(-1),))
        assert head == -1 and len(args) == 5
        assert m.reify(args[0]) == A and m.reify(args[4]) == K
        word, v = pending(m, args[2], 2)
        assert m.reify(v) == -1
        tail, _ = pending(m, word, 2)
        if wrong:
            assert m.reify(tail) == w
            tests["unwrapped"] += 1
        else:
            orig, letter0 = pending(m, tail, 2)
            assert m.reify(orig) == w
            arg, fields = m.wh(letter0, tuple(map(leaf, range(-3, -8, -1))))
            assert arg == -3 and len(fields) == 4 and m.reify(fields[0]) == I
            tests["canonical"] += 1


def operator(b, d, f):
    # J^b(W_x) is represented by x here. This checks only data movement.
    x, w, *flags = [(0, pi(d+2, i)) for i in range(d+2)]
    y = (f, x)
    result = store(I, y, app(flags[0], w, y), (*flags[1:], R))
    return (((delayed(b, result),), read(iterate(0, b, LIT), d)),)


def sample(b, d):
    h = operator(b, d, I)

    def decode(t):
        return read(iterate(t, b, LIT), d)

    def fields(t):
        return tuple(norm((decode(t), pi(d+2, i))) for i in range(d+2))

    # A symbolic header whose κ reading is the supplied word.
    for y in (-1, -2):
        t = delayed(b, header(I, K, y))
        assert fields(t) == (I, y, *[K]*d)
        for i in range(1, d+2):
            t = (h, t)
            flags = [K]*max(0, d-i) + [R]*min(i, d)
            assert fields(t) == (I, y if i <= d else I, *flags)
            tests["duration" if i <= d else "lost"] += 1

    for x, y in ((-1, -2), (-2, -1), (-1, -1)):
        t = delayed(b, store(I, x, y, (R,)*d))
        assert fields((h, t)) == (x, x, *[R]*d)
        tests["same" if x == y else "exchange"] += 1

    for raw in (O, (O, O), I, D, K, R, -5):
        t = raw
        const = operator(b, d, (I,))
        for _ in range(d+1):
            t = (const, t)
        assert fields(t) == (I, I, *[R]*d)
        tests["reset"] += 1


def abstract():
    # The hit word is 0, and a miss wraps the whole incoming state.
    # In a second model the miss keeps its word. Both recognize the same
    # inputs. Only the first has the asserted count of periodic classes.
    for order in range(1, 5):
        xs = range(order)
        for f in product(xs, repeat=order):
            for x, w in product(xs, range(3)):
                y, v = x, w
                y_bad, v_bad = x, w
                for d in range(1, order+2):
                    y, v = f[y], (0 if v == 0 else (y, v))
                    y_bad, v_bad = f[y_bad], v_bad
                    assert (v == 0) == (v_bad == 0) == (w == 0)
                    assert ((x, w) == (y, v)) == (w == 0 and x == y)
                    if w and (x, w) == (y_bad, v_bad):
                        tests["spurious"] += 1
                    tests["period"] += 1
                tests["inputs"] += 1
            tests["functions"] += 1


def main():
    traversals()
    for b in range(4):
        for d in range(1, 6):
            sample(b, d)
    abstract()
    assert tests["spurious"] > 0
    tests.update(stops)
    print(dict(sorted(tests.items())))


if __name__ == "__main__":
    main()
