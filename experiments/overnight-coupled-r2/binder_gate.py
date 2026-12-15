"""Check the two binder positions of §24 in the small list fixture.

Run with python3 -B. The syntax comparisons do not implement the printer
or decide equivalence. The two changes use different proof certificates.
"""
from check import (ap, counts, fields, fst, i, ident, k, k2, lam, normal,
                   parse, snd, spine, step)
from shared_gate import enter, label, verify


def body_call():
    # s in this formula is the enclosing pair name. Use h for it below
    # to avoid every auxiliary name in the protected program.
    p = "(b r r t b)"
    a, c = (label("b", p, side) for side in (fst, snd))
    return parse(f"λr t q h.q (λb.h {a} {c}) {ident}")


def body_test():
    f = parse(f"λx h.h {label(ident, 'x', fst)} {label(ident, 'x', snd)}")
    d = body_call()
    assert normal(d)
    stops = set()
    for tag in [i, k, k2, parse("λj v.j (j v)")]:
        term = ap(i, d, d, tag, i)
        t = term
        for arity in (4, 3, 2, 1):
            h, args = spine(t)
            assert len(args) == arity and normal(h) and all(map(normal, args))
            t = step(t)
        assert lam(t)
        stops.add(t)
        u = t[0]
        h, args = spine(u)
        assert h == i and len(args) == 2
        inner = step(u)
        h, args = spine(inner)
        assert args == [i] and normal(h) and lam(h)
        s, arms = spine(h[0])
        assert s == 1 and len(arms) == 2
        assert all(spine(v[0])[0] == 1 for v in arms)
        actual = (step(inner),)
        assert actual == enter(ap(f, term), 1)
        assert fields(actual) == fields(ap(f, term))
        counts["binder calls"] += 1
    assert len(stops) == 4


if __name__ == "__main__":
    verify()
    body_test()
    print("PASS", dict(sorted(counts.items())))
