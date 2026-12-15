"""Finite controls for the one-redex construction in §§14–15.

The two rows use one fixed payload per index. No proof search or test
for beta inequivalence is performed. Run from this directory with -B.
"""
from itertools import accumulate, product

from check import (ap, counts, fields, fst, i, ident, k, k2, lam, normal,
                   head_path, omega, parse, probes, snd, spine, step, wh)


zero = "(λx p y q.x)"
ignore = f"(λv p k q.{ident})"


def successor(t, branch):
    return f"(λx p y q.y {t} {ident} {branch} {ident})"


def guard(t, x=ident, y=ident):
    return f"({t} {x} {y} {ignore} {ident})"


def label(q, x, branch, mode="base"):
    advance = successor("t", branch)
    prefix = guard("t")
    alternative = {"base": prefix, "discard": guard("t", y="v"),
                   "used": guard("t", x="v")}[mode]

    def generator(h):
        data = f"({h} {ident} {fst})"
        return (f"(λf g t y z.f f g t (a {data}) "
                f"((f f g {advance} y (g f g {advance})) z))")

    old = generator(prefix)
    new = generator(alternative)
    tail = (f"(λf g t.(f f g {advance} (a ({prefix} {ident} {fst})) "
            f"(g f g {advance})) (g f g t))")
    return (f"(λa.{q} {new} {old} {tail} {zero} (a {x}) "
            f"({q} {tail} {old} {tail} {zero}))")


def half(mode):
    p = "(q r r q)"
    return parse(f"λv r q h.h {label('q', p, fst, mode)} {label('q', p, snd)}")


def root(label_term):
    # One identity gate and one complete stage. Compare every child
    # after evaluating only the new printed argument.
    term = label_term[0]
    for _ in range(6):
        term = step(term)
    head, args = spine(term)
    assert len(args) == 5 and args[3][0] == 0
    args[3] = (0, wh(args[3][1]))
    return ap(head, *args), args[3][1]


def calls():
    f = parse(f"λx h.h {label(ident, 'x', fst)} {label(ident, 'x', snd)}")
    for name, point in probes(None, f):
        out = fields(point)
        assert any(fields(ap(f, term)) == out for term in head_path(point, 24)), name
        counts["standard and diagonal probes"] += 1
    d = step(ap(half("base"), i))
    assert normal(d)
    # Independent extraction of the protected last head and both fields.
    protected = step(ap(d, d))
    assert normal(protected) and lam(protected) and lam(protected[0])
    head, args = spine(protected[0][0])
    assert head == 0 and len(args) == 2
    assert fields(ap(i, d, d, i)) == fields(ap(f, ap(i, d, d, i)))
    assert step(ap(half("discard"), i)) == d
    seen = set()
    for z in (i, k, k2, parse(omega)):
        dz = step(ap(half("discard"), z))
        gz = step(ap(dz, dz))
        assert (gz == protected) == (z == i)
        assert gz not in seen
        seen.add(gz)
        term = ap(i, dz, dz, i)
        first, second = fields(term)
        l0, l1 = fields(ap(f, term))
        assert second == l1
        assert root(first) == root(l0)
        assert root(first)[1] == k
        counts["discarded arguments"] += 1
    # Putting K in the used position breaks this particular literal join.
    bad = step(ap(half("used"), k))
    term = ap(i, bad, bad, i)
    left, right = fields(term), fields(ap(f, term))
    assert left[1] == right[1]
    assert root(left[0])[1] == i and root(right[0])[1] == k
    counts["negative controls"] += 1


def indices():
    terms = [zero, zero]
    for depth in range(5):
        for j, branch in enumerate((fst, snd)):
            s = terms[j]
            assert normal(parse(s))
            assert wh(parse(guard(s))) == i
            terms[j] = successor(s, branch)
            counts["Scott index checks"] += 1
        assert parse(terms[0]) != parse(terms[1]), depth


def rotations():
    for length in range(1, 7):
        for charges in product(range(4), repeat=length):
            if sum(charges) >= length:
                continue
            delta = tuple(n - 1 for n in charges)
            sums = list(accumulate(delta, initial=0))
            offset = max(j for j, s in enumerate(sums) if s == max(sums))
            chosen = delta[offset:] + delta[:offset]
            assert max(accumulate(chosen * 2)) < 0
            counts["cycle rotations"] += 1


if __name__ == "__main__":
    indices()
    calls()
    rotations()
    print(dict(counts))
