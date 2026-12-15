"""Two fields, one reserved nonfixed list entry (§56).
Positive levels use a small dummy answer, not the proof enumerator.
"""
from check import (ap, counts, fst, head_path, i, ident, k, k2, lam, normal,
                   pair, parse, probes, shift, snd, spine, step, wh)
from entry_test import a, cell, cell0, gate, item, t
from fresh_gate import free, word
from shared_gate import enter
from single_gate import zero


def succ(index, side):
    return f"(λx p y q.y {index} {ident} {side} (c b))"


def label(q, arg, side, stream=None):
    # At zero return W W A. At positive levels return a two-binder node.
    pos = f"(λm k l v u d s.s (c b) {ident} {ident})"
    start = f"(λj.j {cell0} {cell0} {item('j')})"
    output = f"(t {start} {ident} {pos} {ident} {ident})"
    inc = succ("t", side)
    f = f"(λf g t y z.f f g t (a {output}) ((f f g {inc} y (g f g {inc})) z))"
    g = f"(λf g t.(f f g {inc} (a {output}) (g f g {inc})) (g f g t))"
    run = f"(λu w.u u w {zero} (a {arg}) (w u w {zero}))"
    if stream is not None:
        one = succ(zero, side)
        moved = f"(u u w {one} (a {arg}) (w u w {one}))"
        run = f"(λu w.u u w {zero} (a {stream}) ({moved} (w u w {zero})))"
    return f"(λa.{q} {run} {f} {g})"


def node(q, arg, stream=None):
    first, last = (label(q, arg, s, stream) for s in (fst, snd))
    return f"(λb h.h c {first} {last})"


op = parse("λx c." + node(ident, "(x (c b))"))
simple = parse("λr c." + node(ident, "(r r (c b))"))
basic = ap(simple, simple)
half = parse("λr c q." + node("q", "(q r r (c b) q)"))
p = (ap(i, half, half, 0, i),)
advance = f"(λm.m {item('q')} v)"
n = parse("λr l v c q." + node("q", f"(q r r l {advance} (c b) q)", "v"))


def standard():
    for name, point in probes(None, op):
        out = wh(point)
        h, operands = spine(out[0][0][0])
        assert h == 0 and len(operands) == 3 and operands[0] == 2, name
        assert any(wh(ap(op, v)) == out
                   for v in head_path(point, 24)), name
        counts["standard and diagonal probes"] += 1


def point(tag, v):
    return (ap(i, n, n, tag, v, 0, i),)


def slots(c, u):
    h, args = spine(u[0][0])
    assert h == 0 and args[0] == shift(c, 2) and len(args) == 3
    return [enter(field[0], 3) for field in args[1:]]


def split(u):
    f, xs = spine(u)
    assert len(xs) == 5 and xs[0] == f and xs[3][0] == 0
    return f, xs


def progress(v):
    # A reaches A' under its binders. Check also J(A) reaches A'.
    pending = gate(1, 0)
    assert pending == enter(a[0][0], 4)
    b = ((step(pending),),)
    h, fs = spine(enter(v, 2)[0])
    assert h == 0 and fs[0] == a
    w, entries = spine(fs[1])
    assert w == entries[0] == cell
    z, args = spine(entries[1][0][0][0][0])
    assert z == 2 and args[4] == ap(a, ap(3, 1), 2)
    args[4] = enter(args[4], 2)
    assert ((((ap(z, *args),),),),) == b
    return ap(cell, cell, b)


def joins():
    assert normal(n) and normal(half) and normal(cell)
    updated = progress(t)
    for level in (0, 1, 3, 6):
        c = word(level)
        e = ap(shift(c, 3), 2)
        for fixed in (basic, p):
            left = slots(c, wh(ap(fixed, c)))
            right = slots(c, wh(ap(op, fixed, c)))
            for u, v in zip(left, right, strict=True):
                f, xs = split(v)
                assert xs[3] == ap(0, ap(fixed, e))
                if fixed == p:
                    xs[3] = ap(0, step(xs[3][1]))
                assert ap(f, *xs) == u
                counts["old input checks"] += 1
        for tag in (i, k, k2):
            root = point(tag, t)
            lhs = slots(c, wh(ap(point(tag, updated), c)))
            rhs = slots(c, wh(ap(op, root, c)))
            for u, v in zip(lhs, rhs, strict=True):
                v1 = enter(v, 5)
                f, xs = split(v1)
                assert normal(f) and normal(xs[1])
                assert enter(xs[3][1], 6) == t
                xs[3] = ap(0, updated)
                first, tail = xs[4]
                g, ys = split(first)
                assert g == f and ys[3] == ap(0, ap(root, e))
                # Change t to Q(t') on this route only.
                h, old = spine(step(ys[3][1]))
                assert old[3] == t
                old[3] = pair(a, updated)
                ys[3] = ap(0, ap(h, *old))
                xs[4] = ap(ap(g, *ys), tail)
                assert ap(f, *xs) == u
                counts["two-slot joins"] += 1
                # The opposite insertion gives the same reserved term.
                first1, _ = enter(split(v)[1][4], 3)
                _, old_tail = split(first1)
                assert enter(old_tail[3][1], 6) == t
                # At the next index both generators use the other branch.
                front1 = split(enter(first, 5))[1][3][1]
                back1 = split(enter(ys[4], 3)[0])[1][3][1]
                for item1 in (front1, back1):
                    answer = wh(item1)
                    assert lam(answer[0]) and len(spine(answer[0][0])[1]) == 3
                    assert spine(wh(t)[0])[0] == 0 and not lam(wh(t)[0])
                    counts["nonexchange controls"] += 1


if __name__ == "__main__":
    standard()
    joins()
    print(counts)
