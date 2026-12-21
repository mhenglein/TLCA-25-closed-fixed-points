"""One-state tag and finite table checks for §§208–209.

The λ-calculations use two simple stand-ins for the list classifier.
They do not realize (578a). No bounded miss counts as a negative result.
"""
from collections import Counter
from itertools import product

from argument_row import ALL, P0, cells, check_h
from cuts import D, I, O, app, lam
from inert_row import J, pending, tests as stops
from omega_row import K, LIT, R, driver
from positive_row import shared
from recurrent import pack, pi
from replay import shift
from self_row import A, code, ski
from state_calls import Calls, leaf

tests = Counter()
READ, DATA = pi(5, 4), pi(5, 2)


def header(p, q, field):
    return (app(0, A, shift(p, 1), field, 0, shift(q, 1)),)


def state(p, q, u):
    return header(p, q, (shift(u, 1), 0))


def letter(m, data):
    return lam(5, app(4, shift(data, 5), P0, shift(m, 5), 2))


def calls():
    for ell in (I, ALL):
        kap = letter(LIT, (ell, I))
        # λ f a i p z t q m.  The first q and z are unused.
        w = (2, kap)
        b = letter(0, (ell, pack(1, w)))
        h = lam(8, state(4, 1, (O, cells(w, b))))
        p = code((ski(h), "I"))
        a = (cells((0, 0), letter(LIT, (ell, pack((0, 0), (J, K))))),)
        for q, g in product((K, R, pi(12, 4), pack(K, R), O, (O, O)), (O, (O, O))):
            s = state(p, q, (O, (a, a)))
            m = Calls()
            head, args = m.wh(leaf(app(s, s, app(driver(g), I, I))), (leaf(-1),))
            assert head == -1 and len(args) == 5
            assert m.reify(args[0]) == A and m.reify(args[1]) == p
            assert m.reify(args[3]) == -1

            def check_q(c):
                if q == O:
                    assert pending(m, c, 0) == []
                elif q == (O, O):
                    last, = pending(m, c, 1)
                    assert pending(m, last, 0) == []
                else:
                    assert m.reify(c) == q

            check_q(args[4])
            u, v = pending(m, args[2], 2)
            assert m.reify(v) == -1
            old, next_letter = pending(m, u, 2)
            start, carried = pending(m, old, 2)
            _, original = pending(m, start, 2)
            for i, c in enumerate((next_letter, carried, original)):
                h0, fields = m.wh(c, tuple(map(leaf, (-2, -3, -4, -5, -6))))
                assert h0 == -2 and len(fields) == 4
                assert m.reify(fields[1]) == P0 and m.reify(fields[3]) == -4
                h1, rest = m.wh(c, tuple(map(leaf, (A, p, -8, -9, q))))
                assert h1 == -8 and not rest
                check_h(m, fields[2], g if i == 0 else O)
                if ell == ALL or i == 1:
                    assert m.reify(fields[0]) == I
                else:
                    hd, pair = m.wh(fields[0], (leaf(-7),))
                    assert hd == -7 and len(pair) == 2
                    if i == 0:
                        check_q(pair[0])
                        pending(m, pair[1], 2)
                    else:
                        pending(m, pair[0], 2)
                        assert m.reify(pair[1]) == pack(K)
                tests["letters"] += 1
            tests["calls"] += 1


def box(vectors):
    return tuple(a[0] if len(set(a)) == 1 else None
                 for a in zip(*vectors, strict=True))


def inside(mask, a):
    return all(v is None or v == z for v, z in zip(mask, a, strict=True))


def chain(rows, width):
    boxes = [(None,)*width]
    while True:
        targets = [y for x, y in rows.items() if inside(boxes[-1], x)]
        if not targets:
            return boxes, "empty"
        new = box(targets)
        assert inside(boxes[-1], new)
        if new == boxes[-1]:
            return boxes, "many" if None in new else "one"
        boxes.append(new)
        assert len(boxes) <= width+1


def supported(rows):
    # Independent exhaustive test. Find a nonempty collection of arrows
    # whose targets include every source in their coordinatewise hull.
    arrows = list(rows.items())
    best = "empty"
    for mask in range(1, 1 << len(arrows)):
        pairs = [p for i, p in enumerate(arrows) if mask >> i & 1]
        possible = [set(y[j] for _, y in pairs) for j in range(len(pairs[0][0]))]
        if all(all(len(v) > 1 or a in v for a, v in zip(x, possible, strict=True))
               for x, _ in pairs):
            if any(len(v) > 1 for v in possible):
                return "many"
            best = "one"
    return best


def tag(shape, a):
    return pack(*(pi(m, q) for m, q in zip(shape, a, strict=True)))


def partial(shape):
    domain = list(product(*(range(m) for m in shape)))
    for outputs in product([None]+domain, repeat=len(domain)):
        rows = {x: y for x, y in zip(domain, outputs, strict=True) if y is not None}
        boxes, outcome = chain(rows, len(shape))
        assert supported(rows) == outcome
        tests[outcome] += 1
        if outcome != "many":
            for x in domain:
                for seen in range(len(shape)+1):
                    if x not in rows:
                        break
                    if x == rows[x]:
                        assert outcome == "one"
                        break
                    assert seen < len(shape)
                    x = rows[x]
        yield domain, rows, boxes, outcome


def compile_table(shape, domain, rows, boxes, outcome, f):
    # t has index 0 here. The field positions are shifted again under v.
    k = len(shape)
    src = [app(0, READ, pi(k, j)) for j in range(k)]
    last = boxes[-1]
    chosen = tuple(b or 0 for b in last)
    ordinary = (f, (0, DATA))

    def test(b, yes, no):
        for j, v in reversed(list(enumerate(b))):
            if v is not None:
                yes = app(src[j], *(yes if u == v else no for u in range(shape[j])))
        return yes

    def lookup(pairs, default):
        for x, y in reversed(pairs):
            default = test(x, y, default)
        return default

    g = []
    for j, m in enumerate(shape):
        val = lookup([(x, pi(m, y[j])) for x, y in rows.items()], pi(m, 0))
        for i, b in enumerate(boxes[1:]):
            if b[j] is not None:
                val = test(boxes[i], pi(m, b[j]), val)
                break
        else:
            if outcome == "empty":
                val = test(last, pi(m, chosen[j]), val)
        g.append(val)

    # Open symbolic p at index 1. Use field functions before applying to v.
    act = lookup([(x, 1) for x in rows], (I,))
    if outcome == "empty":
        act = test(last, (shift(ordinary, 1),), act)
    return (header(I, pack(*g), (shift(act, 1), 0)),), chosen


def literal(shape, domain, rows, boxes, outcome):
    h, dest = compile_table(shape, domain, rows, boxes, outcome, (I,))
    end_tag = tag(shape, dest)
    for x in domain:
        start = state(I, tag(shape, x), 0)
        got = shared(((h, start),))
        if x in rows:
            assert got == (state(I, tag(shape, rows[x]), 0),)
            tests["specified"] += 1
        else:
            assert got[0][0][0][0][1] == I
            tests["outside"] += 1

    if outcome == "many":
        return
    for raw in (0, O, (O, O), I, D, K, R, (D, K), header(I, O, O)):
        t = raw
        for _ in boxes:
            t = (shift(h, 1), t)
        expected = header(I, end_tag, I) if outcome == "empty" else state(I, end_tag, 1)
        assert shared(lam(2, t)) == lam(2, expected)
        tests["reset"] += 1
    if outcome == "empty":
        alt, _ = compile_table(shape, domain, rows, boxes, outcome, I)
        # For F = I the old field is returned even at a free variable.
        ready = header(I, end_tag, 1)
        assert shared(lam(2, (shift(alt, 1), ready))) == lam(2, ready)
        assert shared(((ready, DATA),)) == I
        tests["preserved"] += 1


def main():
    calls()
    for shape in ((2,), (3,), (4,), (2, 2)):
        for scenario in partial(shape):
            if shape == (2, 2):
                literal(shape, *scenario)
    for k in range(1, 11):
        xs = [(1,)*i+(0,)*(k-i) for i in range(k+1)]
        rows = dict(zip(xs[:-1], xs[1:], strict=True))
        boxes, outcome = chain(rows, k)
        assert outcome == "empty" and len(boxes) == k+1
        tests["sharp"] += 1
    assert chain({(0, 0): (0, 1), (1, 1): (1, 0)}, 2)[1] == "many"


if __name__ == "__main__":
    main()
    tests.update(stops)
    print(dict(sorted(tests.items())))
