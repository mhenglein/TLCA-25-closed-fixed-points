"""One-state controls for §§210–211. Bounded failure is UNKNOWN.

The first check models the *specified* kernel, including triples, with a
finite collection of tails. The second runs the header, gate and projection
lambda terms. It uses no numerical predicate inside a lambda term.
"""
from collections import Counter
from itertools import product

from cuts import D, I, O, app, lam
from inert_row import pending, tests as stops
from omega_row import K, LIT, R
from positive_row import shared
from recurrent import pack, pi
from replay import shift
from selector_tables import DATA, READ, chain, header, letter, state, supported
from state_calls import Calls, leaf

tests = Counter()
PAIR = list(product(range(2), repeat=2))
BLOCK = {0, 1, 3}  # extra accepted y=3 and rejected y=2 at both tags
W = [("word", i) for i in range(4)]
BINDER = ("binder",)
KAP = ("k",)


def cell(l, w):
    if l == KAP and w[0] == "word":
        return w
    return ("cell", l, w)


def advance(t):
    r, w = t
    # A closed third field (binder) ignores the fresh name.
    inp = w if w == BINDER else cell(KAP, w)
    ok = inp[0] == "word" and inp[1] in BLOCK
    return r, cell(KAP if ok else ("pair", r, inp), inp)


def table(rows):
    by_tag = [{x: y for (q, x), y in rows.items() if q == r} for r in range(2)]
    tags = {}
    for r, group in enumerate(by_tag):
        if not group:
            continue
        outs = {s for s, _ in group.values()}
        if len(outs) > 1:
            return "different_tags"
        if len(group) == 2 and (group[0][1], group[1][1]) == (1, 0):
            return "swap"
        tags[(r,)] = (outs.pop(),)
    boxes, mode = chain(tags, 1)
    assert supported(tags) == mode
    if mode == "one":
        r, = boxes[-1]
        if all(rows.get((r, i)) == (r, i) for i in (0, 1)):
            mode = "copy"
    for r, group in enumerate(by_tag):
        for i, orig in enumerate(W + [("atom",), cell(("bad",), W[0]), ("other",)]):
            if group:
                e = tuple(sorted(group))
                w = cell(KAP, orig) if orig != ("other",) else ("unlisted",)
                hit = w in [W[j] for j in e]
                l = KAP if hit else ("triple", e, w)
                payloads = {y for _, y in group.values()}
                tail = W[payloads.pop()] if len(payloads) == 1 else w
                t = tags[(r,)][0], cell(l, tail)
            else:
                t = r, BINDER
            for s, j in product(range(2), range(4)):
                want = rows.get((r, i)) == (s, j)
                result, target = t, (s, W[j])
                for _ in range(4):
                    assert (result == target) == want
                    target = advance(target)
                    # Code for L(J) is tested one step behind.
                    assert (result == target) == want
                    result = advance(result)
                    tests["same_and_delayed"] += 1
                tests["yes" if want else "no"] += 1
    return mode


def delay(t):
    return lam(2, shift(t, 2))


def branch(z):
    return app(z, lam(7, K), I, lam(5, R))


def read(t):
    return app(t, DATA, R)


def image(x):
    return header(I, K, shift(pack(I, x), 1))


def compiler(f):
    # J0 copies q = K or R, using t κ as the
    # observable field here. No classifier, Y or opaque word assumed.
    kap = pi(5, 2)
    src = app(0, I, I)
    x = (f, read(src))
    field = app(branch(1), (1, kap), shift(pack(I, x), 1))
    q = app(branch(0), (0, READ), K)
    return (delay(header(I, q, field)),)


def literal():
    kap = letter(LIT, I)
    for i, q in enumerate((K, R)):
        for extra in range(4):
            u = app(O, *([D]*extra))
            t = state(I, q, u)
            m = Calls()
            _, *args = reversed(pending(m, leaf((t, kap)), extra+1))
            assert all(m.reify(c) == D for c in args)
            assert m.reify(leaf(branch(t))) == K
            assert m.reify(leaf(branch(delay(t)))) == R
            ans = (compiler(I), t)
            h, fields = m.wh(leaf(app(ans, ans, LIT)), (leaf(-1),))
            assert h == -1 and len(fields) == 5
            assert m.reify(fields[-1]) == (K, R)[i]
            first = pending(m, fields[2], extra+1)
            assert m.reify(first[-1]) == pi(5, 2)
            tests["calls"] += 1

    # F=constant I eliminates every field on the second step.
    for z in (O, (O, O), I, D, K, R, 0, header(I, O, O), (I, O)):
        h = compiler((I,))
        assert shared(((h, (h, z)),)) == (delay(image(I)),)
        tests["reset"] += 1

    for f in (I, K, R, D, (I,), (K,), (R,)):
        t = delay(image(0))
        got = shared(((compiler(f), t),))
        assert got == shared((delay(image((f, 0))),))
        assert shared((read(app(t, I, I)),)) == I
        tests["lift"] += 1

    # Dropping the box stores W itself, making the next update equal.
    for j in BLOCK:
        assert cell(KAP, W[j]) == W[j]
        assert advance((0, BINDER)) != (0, W[j])
        tests["unboxed"] += 1


def main():
    for outputs in product([None]+PAIR, repeat=len(PAIR)):
        rows = {x: y for x, y in zip(PAIR, outputs, strict=True) if y is not None}
        tests[table(rows)] += 1
    literal()
    tests.update(stops)
    print(dict(sorted(tests.items())))


if __name__ == "__main__":
    main()
