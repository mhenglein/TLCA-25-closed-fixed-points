"""Direct controls for labels.md, using Python 3.12 without -O.

Recheck the table's deliveries under a narrower rule than two binders.
Follow literal whole-stage expansions, counting the wrappers without
using any names supplied by a reduction history.
"""
from functools import lru_cache

import heights as syntax
import table_distance as table
from heights import I, OMEGA, app, bind, box
from walk_words import contract, kind


def spine(t):
    args = []
    while kind(t) == "a":
        args.append(t[1])
        t = t[0]
    return t, args[::-1]


def uses(t, i):
    if kind(t) == "x":
        return t == i
    return any(uses(u, i + (len(t) == 1)) for u in t)


def shape(t):
    n = 0
    while kind(t) == "l":
        n += 1
        t = t[0]
    head, args = spine(t)
    return n, head, args


def safe(t):
    # Sufficient conditions only. An unused outer binder can never
    # become the head by reducing or filling a free name.
    n, head, args = shape(t)
    if n == 0:
        return False
    if t == I:
        return True
    if not uses(t[0], 0):
        return True
    if isinstance(head, int) and 0 <= head < n:
        return n == 2 or head != n-1
    return head == OMEGA[0] and bool(args) and args[0] == OMEGA[1]


def checked(t, pos, label):
    red = t
    for bit in pos:
        red = red[int(bit)]
    assert safe(red[0]) or safe(red[1]), label
    return original(t, pos, label)


original = syntax.step


def supplies(t, n):
    for k in reversed(range(n)):
        red = t
        for _ in range(k):
            red = red[0]
        if k == n-1:
            assert not safe(red[0]) and not safe(red[1])
        t = contract(t, "0" * k)
    return t


def width(t):
    h, args = spine(t)
    if len(args) == 3:
        assert shape(h)[:2] == (3, 2)
        return 0
    if len(args) == 6:
        return width(t[0]) + width(t[1])
    assert len(args) == 5 and shape(h)[:2] == (5, 4)
    assert shape(args[0])[:2] == (5, 4)
    assert shape(args[1])[:2] == (3, 2)
    assert kind(args[3]) == "a" and args[3][0] == 0
    return 1 + width(args[4])


def wave(t):
    h, args = spine(t)
    if len(args) == 3:
        return supplies(t, 3)
    if len(args) == 6:
        return wave(t[0]), wave(t[1])
    assert len(args) == 5
    return supplies(app(h, *args[:4], wave(args[-1])), 5)


def starts():
    selector = bind("d q a v w b", ("q", I))
    for label in (I, bind("x y", "x"), bind("x", ("x", "x"))):
        half = bind("x", app("x", selector, I, label, ("x", "x")))
        assert not safe(half)
        assert not safe(syntax.develop(half))
    stage = table.field("iter", "cells", "old")[1][0]
    sizes = [width(stage)]
    for _ in range(4):
        stage = wave(stage)
        sizes.append(width(stage))
    assert sizes == [1, 3, 9, 27, 81]
    assert safe(box(half)) and safe(table.START)
    return sizes


def open_labels():
    # Keep one open argument and one diverging subterm. Take different
    # steps in the two copies of the same label before the root fires.
    selector = bind("d q a v w b", ("q", I))
    body = table.field(I, I, "old")
    field = bind("old", body)
    quote = bind("j", syntax.protect(field))

    def half(label):
        return bind("x", app("x", selector, quote, label, ("x", "x")))

    def free(t, r):
        red = t
        for bit in r:
            red = red[int(bit)]
        assert kind(red) == "a" and kind(red[0]) == "l"
        assert safe(red[0]) or safe(red[1])
        return contract(t, r)

    def decode(t, target):
        if kind(target) == "l":
            return (decode(t[0], target[0]),)
        if kind(target) == "a":
            assert t[0][0] == I
            a, b = free(t, "0")
            return decode(a, target[0]), decode(b, target[1])
        assert t == target
        return t

    label = ((I, "z"), (I, OMEGA))
    u, v = contract(label, "0"), contract(label, "1")
    assert u != v and contract(u, "1") == contract(v, "0")
    for left, right in ((u, v), (v, u)):
        base = half(left), half(right)
        assert not safe(base[0]) and not safe(base[1])
        bottom = half(right), half(right)
        t = contract(base, "")
        assert t == app(half(right), selector, quote, left, bottom)
        t = free(t, "000")
        for m in range(6, 0, -1):
            t = free(t, "0" * m)
        assert t == app(quote, I, bottom)
        t = free(t, "0")
        assert decode(t[0], field) == field
        assert free((field, t[1]), "") == syntax.fill(body, "old", bottom)
        common = ("z", OMEGA)
        next_half = half(common)
        assert syntax.develop(base) == app(
            next_half, selector, quote, common, (next_half, next_half))
    return 2


def supports():
    # Keep every possible terminal state, including jumps to a new
    # printed index much larger than the depth still available.
    @lru_cache(None)
    def ends(h, k, i):
        if h == 0:
            return set() if k else {i}
        out = ends(h-1, max(k-1, 0), i).copy()
        for j in (0, 1, 2, 4, 8, 9, 31, 100000):
            out.update(ends(h-1, j, j+1))
        return out

    checks = 0
    for r in range(6):
        for h in range(12):
            for k in range(12):
                for i in range(k+r+2):
                    assert all(j <= h+r+1 for j in ends(h, k, i))
                    checks += 1
    return checks


if __name__ == "__main__":
    try:
        table.step = syntax.step = checked
        table.controls()
    finally:
        table.step = syntax.step = original
    print("widths", starts())
    print("open labels", open_labels())
    print("indices", supports())
