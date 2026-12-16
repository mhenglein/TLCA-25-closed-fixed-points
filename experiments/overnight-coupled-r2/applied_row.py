"""Checks for a row tested after application, §70. Run with python3 -B.

Use power_paths' small reference printer. Its generators and Scott
indices are real lambda terms. It has no general enumeration of proofs.
Checks concern contractions and selected positions, not inequivalence.
"""
from itertools import product

from check import (ap, counts, fields, i, k, k2, lam, normal, omega, pair,
                   parse, shift, spine, step, sub)
from power_paths import fixture
from shared_gate import enter


def ordered(side, own, other):
    return pair(own, other) if side == 0 else pair(other, own)


def compress(t, receiver, depth=0):
    # Remove the receiver redex on the front and in every generator.
    if isinstance(t, int):
        return t
    if lam(t):
        return (compress(t[0], receiver, depth + 1),)
    if t[0] == depth:
        # Leave the actual operand unchanged. The initial data of
        # each test are closed and contain no reference to the receiver.
        return step((receiver, shift(t[1], -1, depth)))
    return tuple(compress(u, receiver, depth) for u in t)


def base(f, side, payload, receiver=i):
    label = fields((f, payload))[side]
    gate, args = spine(step(label[0]))
    args[-1] = step(args[-1])
    return compress(ap(gate, *args), receiver)


def actual(f, s):
    om = parse(omega)
    constant = (i,)
    for side in range(2):
        f0, parts = spine(base(f, side, s))
        assert normal(f0) and f0 == parts[0]
        g0, zero = parts[1:3]
        assert normal(g0) and normal(zero)
        assert parts[3] == s and parts[4] == ap(g0, f0, g0, zero)
        assert f0 != spine(base(f, 1-side, s))[0]
        # Open the last binder of a proper generator prefix. The
        # forwarder at a new stage is of this side even after opening.
        for length in range(1, 5):
            args = parts[:length] + [0]*(5-length)
            n = enter(ap(f0, *args), 5)
            assert spine(n)[0] == f0 and spine(n)[1][0] == f0
            counts["stage prefixes"] += 1
        tail = enter(ap(g0, f0, g0, 0), 3)
        assert spine(tail[0])[0] == f0
        assert tail[1] == ap(g0, f0, g0, 0)
        counts["tail prefixes"] += 1

        def half():
            # Under r,u,t,q,a the indices of q,r,u,t are 1,4,3,2.
            call = ap(1, 4, 4, 3, 2, 1)
            data = ordered(side, call, 3)
            b = ap(1, f0, f0, g0, zero, data, ap(1, g0, f0, g0, zero))
            for _ in range(5):
                b = (b,)
            return b

        d = half()
        assert normal(d)
        for u in (i, om, fields((f, s))[1-side]):
            before = [set() for _ in range(5)]
            for tag in (i, k, k2, parse("λx y z.x"), om):
                w = ap(i, d, d, u, tag, i)
                v = w
                for layer in range(5):
                    assert not lam(v)
                    assert v not in before[layer]
                    before[layer].add(v)
                    v = step(v)
                    counts["pending stops"] += 1
                assert lam(v)
                body = step((v, i))
                assert body == step((v, k))  # ignores the receiver
                head, args = spine(step(body))
                args[-1] = step(args[-1])
                curr = ap(head, *args)
                data = ordered(side, w, u)
                assert curr == base(f, side, data)
                counts["applied row equations"] += 1
                for depth in range(3):
                    curr = enter(curr, 5)
                    op, xs = spine(curr)
                    assert op == f0 and enter(xs[3], 5 if depth == 0 else 9) == s
                    curr = xs[-1][0]
                    assert spine(curr)[1][3] == data
                    assert fields(data)[side] == w
                    counts["payload transfers"] += 1

        # If the receiver drops its input, both target rows coalesce.
        assert base(f, side, s, constant) == base(f, side, k, constant)
        assert base(f, side, s, i) != base(f, side, k, i)
        counts["constant controls"] += 1


def last_field(f, s):
    # The terminal need only yield one reference field. Change the
    # variable-headed opposite field under a local name and check the
    # chosen side independently of the other after substitution.
    for side, q, tag in product(range(2), (i, k, k2), (k, parse(omega))):
        b = fields((f, s))[side]
        raw = ordered(side, (0, 1), (1, tag))
        result = sub(sub(raw, q), b)
        entries = fields(result)
        assert entries[side] == (q, b)
        assert entries[1-side] == (b, tag)
        if q == i:
            assert step(entries[side]) == b
        counts["terminal substitutions"] += 1


if __name__ == "__main__":
    program, reference = fixture()
    actual(program, reference)
    last_field(program, reference)
    print(dict(counts))
