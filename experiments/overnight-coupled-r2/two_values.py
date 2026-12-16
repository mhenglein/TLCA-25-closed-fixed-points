"""Finite tests for the two-value instruction and its consequences in §§41–42. Run with python3 -B.

Use the single-print data of power_paths. These tests inspect literal
beta steps and small path certificates. They do not run the enumerator
or decide conversion or display height for general untyped terms.
"""
from check import (ap, counts, fields, fst, i, ident, lam, normal, pair, parse,
                   shift, snd, spine, step)
from power_paths import fixture
from shared_gate import enter, shared
from single_gate import guard


def gate(f, s):
    # Use the same fixed print program as the ordinary list fixture.
    old = spine(s)[1][0]

    def row(side):
        raw = shared("q", "(q r r q)", side)
        print_call = f"({guard('t')} {ident} {fst})"
        assert raw.count(print_call) == 2
        return raw.replace(print_call, f"({guard('t')} {ident} u u {ident})")

    make = parse(f"λu r q h.h {row(fst)} {row(snd)}")
    d = step((make, old))
    p = ap(i, d, d, i)
    g, other = step((d, d)), step((old, old))
    assert normal(d) and normal(g) and normal(other)
    assert enter(p, 2) == (g, i) and enter(s, 2) == (other, i)
    assert other != g
    assert step((other, i)) == step((f, s))
    for q, target in zip(fields(step((g, i))), fields((f, p))):
        root, args = spine(step(target[0]))
        args[-1] = step(args[-1])
        assert enter(q[0], 3) == ap(root, *args)
        counts["checked gate fields"] += 1


def receivers(f, s):
    # Keep a=0 free. Count the code wrappers at which the forwarding
    # receiver must work, including inside both generators at fresh t.
    for original in fields((f, s)):
        for kind in ("a", "(λu.a u)", "(λu.a ((λr.r) u))", "(λu.a a)"):
            q = parse(f"λa.{kind}")[0]
            actual = step((original, q))

            def restore(t, level):
                if t == level or isinstance(t, int):
                    return t
                if lam(t):
                    return (restore(t[0], level + 1),)
                # q has no other free name. Reconstruct it at this depth.
                if kind != "a":
                    if t[0] == shift(q, level):
                        out = step(t)
                        assert out[0] == level
                        if "λr" in kind:
                            out = (out[0], step(out[1]))
                        counts["receiver applications"] += 1
                        return out
                return restore(t[0], level), restore(t[1], level)

            value = restore(actual, 0)
            assert (value == original[0]) == (kind != "(λu.a a)")
            counts["receiver cases"] += 1


def instruction(f, s):
    # R(z) is the pair of two supplied labels. Filling both holes with
    # the reference fields gives the first pair of S. At each path
    # position just one field advances. All parameters here are closed.
    base = tuple(fields((f, s)))
    assert pair(*base) == enter(s, 3)
    for m, n in ((1, 1), (1, 3), (2, 2)):
        for start in (0, 1):
            w = [base]
            for _ in range(n):
                new = pair(*w[-1])
                for depth in reversed(range(m)):
                    choice = (depth + start) % 2
                    args = list(base)
                    args[choice] = fields((f, new))[choice]
                    new = pair(*args)
                w.append(tuple(fields((f, new))))

            def input_of(label, side):
                stop = step(label[0])
                fn, args = spine(stop)
                assert len(args) == 5 and fn == args[0]
                assert args[3][0] == 0
                term = args[3][1]
                assert fields((f, term))[side] == label
                return term

            # Expand S on precisely the chosen sites. All three steps
            # of its expansion are free as checked in gate().
            def expansion(depth, round_num):
                if not round_num:
                    return s
                args = list(fields(enter(s, 3)))
                if depth == m:
                    entries = [expansion(0, round_num - 1)] * 2
                else:
                    entries = [s, s]
                    entries[(depth + start) % 2] = expansion(depth + 1, round_num)
                for j, entry in enumerate(entries):
                    assert input_of(args[j], j) == s
                    args[j] = fields((f, entry))[j]
                return pair(*args)

            last = expansion(0, n)
            assert tuple(fields((f, last))) == w[-1]
            assert pair(*w[-1]) == step((f, last))
            for index in range(n, 0, -1):
                for side in (0, 1):
                    term = input_of(w[index][side], side)
                    for depth in range(m):
                        choice = (depth + start) % 2
                        current = fields(term)
                        assert current[1-choice] == base[1-choice]
                        term = input_of(current[choice], choice)
                    assert term == pair(*w[index-1])
                    assert term != pair(*w[index])  # off by one
                    counts["literal paths"] += 1
            counts["certificates"] += 1


def finite_controls():
    # Finite hypotheses only. No assumption about lambda definability.
    from itertools import product
    for inputs, outputs in ((2, 2), (2, 3), (3, 3)):
        # Fix the first coordinate as the supplied one in (75).
        # All choices on the face x=0. The other rows have value x.
        rows = range(inputs)
        ok = []
        for face in product(range(outputs), repeat=inputs):
            if 0 not in face:
                continue
            if any(0 < v < inputs for v in face):
                # Replacing x=0 by x=v keeps the same output v.
                # The sibling in the proof would have to exchange 0,v.
                continue
            ok.append(face)
        if inputs == outputs:
            assert ok == [(0,) * inputs]
        else:
            assert (0, 2) in ok  # no row x=2 to compare
        counts["faces with no forced exchange"] += len(ok)

    # Worst case over strict decreases in a chain of n abstract values.
    for n in range(2, 10):
        live = set(range(n))
        for j in range(1, n):
            live = {y for x in live for y in range(max(1, x))}
            assert live == set(range(n - j))
            counts["descent steps"] += 1
        assert live == {0}
        # A fixed nonzero entry spoils the bound, even for a weak decrease.
        assert all(max(1, x - 1) <= x for x in range(1, n))
        assert max(1, 1 - 1) == 1


if __name__ == "__main__":
    program, reference = fixture()
    gate(program, reference)
    receivers(program, reference)
    instruction(program, reference)
    finite_controls()
    print(dict(counts))
