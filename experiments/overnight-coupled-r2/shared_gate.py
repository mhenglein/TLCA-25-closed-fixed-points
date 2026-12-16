"""Finite checks for the shared generator in §21. Run with python3 -B.

Use the small constant-print fixture in single_gate, not a universal printer.
The inequalities below compare syntax at the displayed stops only.
"""
from check import (ap, counts, fields, fst, head_path, i, ident, k, k2,
                   lam, normal, omega, parse, probes, snd, spine, step, wh)
from single_gate import guard, half, label, successor, zero


def generators(side, vary=False):
    # Extract the exact normal generators from the single-gate fixture.
    # They have free stage name a under the label's outer abstraction.
    plain = label("q", "x", side, "discard" if vary else "base")
    prefix, suffix = "(λa.q ", f" {zero} (a x)"
    code = plain[len(prefix):plain.index(suffix)]
    assert plain.startswith(prefix) and code.startswith("(λf")
    # Find the end of the first generator and of its duplicate.
    ends = []
    n = 0
    for j, c in enumerate(code):
        n += (c == "(") - (c == ")")
        if c == ")" and not n:
            ends.append(j+1)
    a, b, c = ends
    assert c == len(code)
    first, second, tail = code[:a], code[a:b].strip(), code[b:c].strip()
    assert first == (second.replace(guard("t"), guard("t", y="v")) if vary else second)
    return first, tail


def shared(q, x, side, vary=False):
    first, tail = generators(side, vary)
    run = f"(λu w.u u w {zero} (a {x}) (w u w {zero}))"
    return f"(λa.{q} {run} {first} {tail})"


def variant():
    p = "(q r r q)"
    return parse(f"λv r q h.h {shared('q', p, fst, True)} {shared('q', p, snd)}")


def enter(t, n):
    for _ in range(n):
        t = step(t)
    return t


def verify():
    f = parse(f"λx h.h {label(ident, 'x', fst)} {label(ident, 'x', snd)}")
    for name, point in probes(None, f):
        out = fields(point)
        assert any(fields(ap(f, term)) == out for term in head_path(point, 24)), name
        counts["standard and diagonal probes"] += 1
    template = variant()
    d = step(ap(template, i))
    g = step(ap(d, d))
    assert normal(d) and normal(g)
    assert lam(g) and lam(g[0]) and spine(g[0][0])[0] == 0
    for z in (i, k, k2, parse(omega)):
        dz = step(ap(template, z))
        gz = step(ap(dz, dz))
        # Count arguments of bound q even when a subterm has no normal form.
        old = step(ap(half("discard"), z))
        for gate, size in ((gz, 3), (step(ap(old, old)), 6)):
            head, args = spine(gate[0][0])
            assert head == 0 and len(args) == 2
            for lab in args:
                fun, operands = spine(lab[0])
                assert fun == 2 and len(operands) == size
                counts["bound heads"] += 1
        term = ap(i, dz, dz, i)
        assert enter(term, 2) == ap(gz, i)
        for j, (a, b) in enumerate(zip(fields(term), fields(ap(f, term)))):
            actual = enter(a[0], 3)
            ordinary = enter(b[0], 1)
            op, args = spine(ordinary)
            assert len(args) == 5 and op == args[0] and normal(op)
            args[-1] = step(args[-1])
            ordinary = ap(op, *args)
            altered = not j and z != i
            assert (actual != ordinary) == altered
            first, args = spine(actual)
            assert first == args[0] and ((first != op) == altered)
            # At zero the changed argument disappears from the print,
            # but it is still present in the generator passed on.
            for _ in range(3):
                actual = enter(actual, 5)
                ordinary = enter(ordinary, 5)
                hf, af = spine(actual)
                ho, ao = spine(ordinary)
                assert len(af) == len(ao) == 5
                assert hf == af[0] == first and ho == ao[0] == op
                assert af[3][0] == ao[3][0] == 0
                assert wh(af[3][1]) == wh(ao[3][1]) == k
                counts["retained generators"] += 1
            counts["shared fields"] += 1


def active(tag, side):
    f, g = generators(side)
    # Only change the last ignored operand of the inlined successors.
    old = successor("t", side)
    new = f"(λx p y k.y t {ident} {side} (q (λh.{ident}) {tag}))"
    assert f.count(old) == g.count(old) == 2
    f, g = f.replace(old, new), g.replace(old, new)
    return f"(λa.{f} {f} {g} {zero} (a (q r r q)) ({g} {f} {g} {zero}))"


def active_checks():
    f = parse(f"λx h.h {label(ident, 'x', fst)} {label(ident, 'x', snd)}")
    pending = set()
    for tag in (ident, fst, snd):
        d = parse(f"λr q h.h {active(tag, fst)} {active(tag, snd)}")
        g = step(ap(d, d))
        pending.add(g)
        p = ap(i, d, d, i)
        assert enter(p, 2) == ap(g, i)
        for j, raw in enumerate(spine(g[0][0])[1]):
            # Bound q is at index 2 under the stage binder.
            initial = raw[0]
            first, parts = spine(initial)
            assert normal(first) and len(parts) == 5 and first == parts[0]
            assert parts[3] == (0, ap(2, d, d, 2))
            for _ in range(3):
                initial = enter(initial, 5)
                head, args = spine(initial)
                assert head == first and len(args) == 5
                assert args[4][0] and spine(args[4][0])[1][3] == (0, ap(2, d, d, 2))
                # Follow the old payload in the new item.
                initial = args[4][0]
                counts["prepaid blocks"] += 1
            actual = fields(p)[j][0]
            expected = enter(fields(ap(f, p))[j][0], 1)
            hf, af = spine(expected)
            af[-1] = step(af[-1])
            expected = ap(hf, *af)
            # Remove only the displayed I (λh.I) tag in the generators.
            # Never descend into the two halves inside the payload.
            change = parse(f"{ident} (λh.{ident}) {tag}")
            def reset(t):
                if t == d or isinstance(t, int):
                    return t
                if t == change:
                    counts["restored operands"] += 1
                    return enter(t, 2)
                return tuple(reset(a) for a in t)
            assert reset(actual) == expected
            counts["active fields"] += 1
    assert len(pending) == 3


if __name__ == "__main__":
    verify()
    active_checks()
    print("PASS", dict(sorted(counts.items())))
