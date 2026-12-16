"""Finite beta controls for §§43–44. Run with python3 -B.

Free indices 0 and 1 are f and x respectively. Inspect the tuple
operator, its law on a free tuple, exact finite output lengths, and
prefixes on two nonterminating examples. No universal proof search.
"""
from check import ap, counts, i, ident, k, k2, lam, normal, omega, parse, shift, spine, step
from shared_gate import enter
from power_paths import apply_many, fixture


def tuple_of(xs):
    return (ap(0, *(shift(x, 1) for x in xs)),)


def project(q, j, t):
    sel = q - j - 1
    for _ in range(q):
        sel = (sel,)
    return ap(t, sel)


def rotor(q):
    # In the body, the tuple is 0 and f is 1.
    parts = [project(q, j, 0) for j in range(q)]
    return (tuple_of([*parts[1:], ap(1, parts[0])]),)


def read(t, fuel=1500):
    # Exactly the unique chain of unary free f's, ending at a free
    # name possibly carrying one selector. Never descend under f by beta.
    k = 0
    for _ in range(fuel):
        h, xs = spine(t)
        assert xs or not lam(h)
        if h == 0 and len(xs) == 1:
            k += 1
            t = xs[0]
        elif not lam(h):
            return k, t
        else:
            t = step(t)
    raise AssertionError("UNKNOWN: exposed prefix too short")


def slowed(q, church, x):
    return project(q, 0, ap(church, rotor(q), tuple_of([x] * q)))


def finite():
    assert tuple_of([1]) != 1
    for q in (1, 2, 3, 5):
        # No eta. On a fresh arbitrary tuple z only compare projections.
        root = apply_many(rotor(q), q, 2)
        for j in range(q):
            expected = project(q, j, 2)
            assert read(project(q, j, root)) == (1, expected)
            counts["free projections"] += 1
        for d in sorted({0, 1, q-1, q, q+1, 2*q, 2*q+1}):
            # Church d = λf x.f^d x.
            numeral = ((apply_many(1, d, 0),),)
            left = slowed(q, numeral, 1)
            assert read(left) == (d // q, 1)
            assert read(slowed(q, numeral, ap(0, 1))) == (1 + d // q, 1)
            counts["finite inputs"] += 1
            # The recursive result must be based at the unchanged input.
            assert read(slowed(q, numeral, left)) == (2*(d // q), 1)
            counts["compositions"] += 1


def infinite():
    plain = parse("λf x.(λs.f (s s)) (λs.f (s s))")
    c = f"(λr y k.k {ident} (r r (f y)))"
    b = f"(λr t.f (r r (λk.k {ident} t)))"
    hidden = parse(f"λf x.{b} {b} ({c} {c} x)")
    for q in (1, 2, 3):
        for church in (plain, hidden):
            t = slowed(q, church, 1)
            # Each q advances give one more exposed f.
            for _ in range(3):
                for _ in range(100):
                    if spine(t)[0] == 0:
                        assert t[0] == 0
                        t = t[1]
                        counts["infinite prefix outputs"] += 1
                        break
                    t = step(t)
                else:
                    raise AssertionError("UNKNOWN: output budget exhausted")


def charges():
    for d in range(65):
        k = 0
        for p in range(1, 9):
            k += d // (2**p)
            assert k <= d - (d > 0)
            # Suffix at d=0 is a useful boundary case.
            for proof_cost in (0, 2, 7):
                m = proof_cost + 1
                assert k + proof_cost < d + m
            counts["prefix costs"] += 1
    # Reusing q=2 three times would lose this guarantee.
    assert sum(4 // q for q in (2, 2, 2)) > 4 + 1
    # Composition at all dyadic speeds, reducing innermost first.
    for d in (0, 1, 3, 4, 7, 8):
        numeral = ((apply_many(1, d, 0),),)
        length = 0
        for q in (2, 4, 8):
            length, last = read(slowed(q, numeral, apply_many(0, length, 1)))
            assert last == 1
        assert length == sum(d // q for q in (2, 4, 8))
        counts["dyadic compositions"] += 1


def tagged(q):
    # Extra final place is the tag. The rotating data never reads it.
    parts = [project(q+1, j, 0) for j in range(q+1)]
    return (tuple_of([*parts[1:q], ap(1, parts[0]), parts[-1]]),)


def distinct():
    tags = (i, k, k2)
    assert len(set(tags)) == len(tags) and all(map(normal, tags))
    zero = parse(omega)
    raw = parse(f"λr t.({omega}) (r r t)")
    for b in tags:
        v = ap(raw, raw, b)
        assert enter(v, 2) == ap(zero, v)
        counts["inert anchors"] += 1

    # This p is productive. It is fixed on fixed inputs. Even with a
    # single argument the bare open equation (55) cannot be inferred.
    carried = parse("λf x.(λr t.f (r r (f t))) (λr t.f (r r (f t))) x")
    for q in (1, 2, 4):
        g = tagged(q)
        for j in range(q):
            actual = project(q + 1, j, apply_many(g, q, 2))
            assert read(actual) == (1, project(q + 1, j, 2))
            counts["tagged projections"] += 1
        last = project(q + 1, q, apply_many(g, q, 2))
        assert read(last) == (0, project(q + 1, q, 2))
        args = [tuple_of([1]*q + [b]) for b in tags]
        for a, b in zip(args, tags):
            assert enter(project(q + 1, q, ap(g, a)), 1+2*(q+2)) == b
            counts["tag returns"] += 1
        for j in range(len(tags)):
            for d in (0, 1, q, q+1):
                # λf x1 x2 x3.f^d xj
                term = apply_many(len(tags), d, len(tags)-1-j)
                for _ in range(len(tags)+1):
                    term = (term,)
                actual = project(q + 1, 0, ap(term, g, *args))
                assert read(actual) == (d // q, 1)
                counts["tagged finite inputs"] += 1
        t = project(q + 1, 0, ap(carried, g, args[0]))
        for _ in range(2):
            for _ in range(150):
                h, xs = spine(t)
                if h == 0:
                    assert len(xs) == 1
                    t = xs[0]
                    counts["tagged infinite outputs"] += 1
                    break
                t = step(t)
            else:
                raise AssertionError("UNKNOWN: tagged budget exhausted")


if __name__ == "__main__":
    fixture()
    finite()
    infinite()
    charges()
    distinct()
    print(dict(counts))
