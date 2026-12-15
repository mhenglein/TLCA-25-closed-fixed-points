"""Closed split and inert input controls, §§63–64. Run with python3 -B.

The small printer in power_paths prints only the reference. These
are literal beta and position checks, with neither an unbounded
enumerator nor a decision procedure for the fixed point equation.
"""
from itertools import product

from check import ap, counts, fields, i, k, k2, lam, omega, parse, shift, spine, step, sub, theta
from head_marks import erase, kind, plug, tick
from power_paths import fixture
from shared_gate import enter


om = parse(omega)
fix = ap(parse(theta), parse(theta))


def fill(t, value):
    if kind(t) == 3:
        assert t[0] == om
        return value   # Only closed changes.
    if kind(t) == 0:
        return t
    return tuple(fill(u, value) for u in t)


def inert():
    # Compare projection through a real beta step, including under a binder.
    for body in ('a', 'b', 'a a', 'λb.a (a b)', 'λb.b (λc.a c)'):
        term = parse('λb a.' + body)[0][0]
        for data in (tick(om), ap(tick(om), 0), (ap(tick(om), 1),)):
            w = plug(term, data)
            assert erase(w) == sub(term, erase(data))
            for val in (om, i, k, k2):
                assert fill(w, val) == sub(term, fill(data, val))
                counts['inert replays'] += 1
    assert step(om) == om
    # A newly supplied binder can consume its operand, but that step
    # need not be taken when replaying the unmarked exterior.
    assert step(fill((tick(om), k), i)) == k


def controls(f, s):
    bases = tuple(step(label[0]) for label in fields((f, i)))

    def stage(t, side):
        # t already sits below the pair and stage binders.
        base = bases[side]
        h, args = spine(base)
        assert h == args[0] and args[3] == (0, i)
        return ap(h, *args[:3], (0, t), args[4])

    def extra(side, active, aux):
        # Move the old active slot down one level. Right before
        # inserting the new front, the actual literal front prints S.
        w = enter(stage(active, side), 5)
        h, xs = spine(w)
        assert enter(xs[3][1], 5) == s
        assert spine(xs[4][0])[1][3] == (0, active)
        return ap(h, *xs[:3], (0, aux), xs[4])

    def header(t):
        h, xs = spine(t[0])
        assert lam(t) and h == 0 and len(xs) == 2
        return xs

    def split(side):
        # λx y s.s (λa. ...) (λa. ...). Extra sites use the
        # surrounding variables s,a as well as both inputs.
        args = []
        for j in range(2):
            chosen = 3 if j == side else 2
            aux = ap((s,), ap(1, 0, 3, 2))
            args.append((extra(j, chosen, aux),))
        return (((ap(0, *args),),),)

    def slots(result, side):
        f0, xs = spine(header(result)[side][0])
        assert f0 == xs[0] and xs[3][0] == 0
        assert step(xs[3][1]) == s
        return spine(xs[-1][0])[1][3][1]

    for side in (0, 1):
        op = split(side)
        for x, y in product((om, i, k), repeat=2):
            output = enter(ap(op, x, y), 2)
            assert slots(output, side) == x and slots(output, 1-side) == y
            counts['two-slot assignments'] += 2
        # A selector at a free y. Its opposite slot has the input
        # even after a long series of first-coordinate unfoldings.
        raw = ap(fix, (ap(op, 0, 1),))
        u = raw
        for depth in range(4):
            pair = enter(u, 5)
            assert slots(pair, 1-side) == 2*depth+2
            u = slots(pair, side)
            assert u == shift(raw, 2*depth+2)
            counts['open paths'] += 1

        # Check the equations synchronizing two selectors. X = P(Q X).
        def p(y):
            return ap(fix, (ap(op, 0, shift(y, 1)),))

        def q(x):
            return ap(fix, (ap(op, shift(x, 1), 0),))

        x = ap(fix, (p(q(0)),))
        y = q(x)
        assert enter(x, 3) == p(y)
        lhs = enter(p(y), 3)
        rhs = enter(y, 3)
        assert lhs == ap(op, p(y), y)
        assert rhs == ap(op, x, y)
        assert ap(op, enter(x, 3), y) == lhs
        counts['synchronizations'] += 1

    # A depth-d output tree made of literal stages, read under the
    # ordinary binder order. Use a second implementation via F at
    # equal inputs and compare each variable before instantiation.
    def encode(tags):
        if len(tags) == 1:
            return tags[0]
        m = len(tags)//2
        pieces = [encode(tags[:m]), encode(tags[m:])]
        xs = [(stage(shift(t, 2), j),) for j, t in enumerate(pieces)]
        return (ap(0, *xs),)

    def read(t, depth, liftby=0):
        if not depth:
            return [t-liftby if isinstance(t, int) else t]
        out = []
        for v in header(t):
            out.extend(read(spine(v[0])[1][3][1], depth-1, liftby+2))
        return out

    def constant(v, d):
        if not d:
            return v
        a = constant(v, d-1)
        return (ap(0, *((step(w[0]),) for w in fields((f, a)))),)

    for d in (1, 2, 3):
        cases = list(product((0, 1), repeat=2**d)) if d < 3 else [
            (1,)*8, (0,)*8, (1,0)*4, (0,)*7+(1,)]
        expected = {val: constant(val, d) for val in (om, i)}
        for assignment in cases:
            t = encode(assignment)
            assert tuple(read(t, d)) == assignment
            for val in (om, i):
                diag = sub(sub(t, val), val)
                assert diag == expected[val]
            # A literal Omega leaf passes the all-Omega test and fails at I.
            bad = encode((om,)+assignment[1:])
            assert sub(sub(bad, om), om) == expected[om]
            assert sub(sub(bad, i), i) != expected[i]
            counts['tree assignments'] += 1


if __name__ == '__main__':
    controls(*fixture())
    inert()
    print(dict(counts))
