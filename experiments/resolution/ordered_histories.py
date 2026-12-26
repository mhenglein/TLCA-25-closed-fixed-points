"""Direct controls for ordered-histories.md, on the finite field in payments.

Use Python 3.12 with assertions enabled. Check each labelled contraction
against the ordinary unlabelled beta step, including work under a binder.
No self-referential proof enumeration or solver is run here.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import payments as p
from heights import app, bind, pair, I
from walk_words import positions, contract, redexes
from weighted_trials import at, put, variables, label, erase, only_path


def prefix(w, t):
    return w + t[0], t[1]


def beta(root):
    w, ((b, (body,)), operand) = root

    def supply(v, x, n):
        if not isinstance(x, int) or x < n:
            return v, x
        if x > n:
            return v, x - 1

        def shift(h, y, d):
            return h, y + n if isinstance(y, int) and y >= d else y

        return prefix(v + (("A", b),), variables(operand, shift))

    return prefix(w + (("R", b),), variables(body, supply))


def steps(t, *paths):
    for k in paths:
        expected = contract(erase(t), k)
        t = put(t, k, beta(at(t, k)))
        assert erase(t) == expected
    return t


def fits(t, w):
    """Match the first entry to any sibling, with its own immediate children."""
    if not t:
        return True
    (tag, child), *rest = t
    return any(tag == k and fits(child, a) and fits(rest, w[i + 1:])
               for i, (k, a) in enumerate(w))


def patterns(d):
    if not d:
        return [()]
    s = patterns(d - 1)
    return [()] + [((k, x),) + y for k in ("A", "R") for x in s for y in s]


def fresh(t):
    return label(t, lambda _: ())


Bg = bind("x", app("x", "g", "x", p.D, I, ("x", "x")))
T = bind("s w g d", pair(("d", Bg), app("s", "s", ("w", "w"), ("w", "g"), "d")))
C = app(T, T, I, p.M, p.B)
mark = "1" + "000001"  # M under the right B
first, tail = "001", "01"


def emit(t):
    return steps(t, "000", "00", "0", "", tail + "01", tail + "001")


def emissions(t, count):
    """Ground interiors, possibly nonempty words on the two worker roots."""
    u, m = at(t, "001")[0], at(t, "01")[0]
    for _ in range(count):
        saved = t
        t = steps(t, "000")
        b = at(t, "000")[0]
        t = steps(t, "00")
        c = at(t, "00")[0]
        t = steps(t, "0", "")
        v = (("A", b),) + u
        z = (("A", c),) + m
        assert erase(at(t, first)) == p.P and at(t, first + mark)[0] == z
        opened = steps(t, first)
        assert erase(at(opened, first + "1")) == p.P
        assert at(opened, first + "1" + mark)[0] == z
        t = at(t, tail)
        assert at(t, "0010")[0] == v and at(t, "0011")[0] == v
        assert at(t, "010")[0] == v and at(t, "011")[0] == z
        t = steps(t, "01", "001")
        assert erase(t) == C and t == at(emit(saved), tail)
        u = (("R", v), ("A", v)) + v
        m = (("R", v), ("A", v)) + z
        assert at(t, "001")[0] == u and at(t, "01")[0] == m
    return t


def seeds():
    assert not redexes(T) and redexes(C) == ["000"]
    assert erase(at(fresh(p.P), mark)) == p.M
    source = fresh(C)
    out = emissions(source, 10)
    emissions(out, 4)
    restart = put(source, "001", prefix((("R", ()),), at(source, "001")))
    restart = put(restart, "01", prefix((("A", ()),), at(restart, "01")))
    emissions(restart, 7)
    print("21 emissions, exact updates and rightmost M before and after opening")

    assert not fits((("A", ()),), (("R", (("A", ()),)),))
    for d, n in enumerate((1, 3, 19, 723)):
        test = patterns(d)
        assert len(test) == len(set(test)) == n
        tree = fresh(C)
        for _ in range(d):
            tree = at(emit(tree), tail)
        w = at(emit(tree), first + mark)[0]
        assert all(fits(z, w) for z in test)
        # The block of all R entries needs at least d R siblings.
        if d:
            previous = fresh(C)
            for _ in range(d - 1):
                previous = at(emit(previous), tail)
            prev = at(emit(previous), first + mark)[0]
            assert not fits((("R", ()),) * d, prev)
        print("depth", d, "patterns", n, "emission", d + 1)


def occurrences(t):
    return {path: at(t, path + mark)[0] for path, s in positions(erase(t))
            if s == p.P}


def size(w):
    return sum(1 + size(c) for _, c in w)


def later_copy():
    """An endpoint-only scan of literal P overlooks the next new occurrence."""
    slot = only_path(p.field(0, "slot"), "slot")

    def box(a):
        return bind("k", ("k", a))

    r = bind("s u", p.field(0, app("s", "s", box(pair(p.P, ("u", I))))))
    x = fresh(app(r, r, box(C)))
    state = "101"  # last argument, binder body, operand
    z = at(emit(fresh(C)), first + mark)[0]
    assert z == (("A", (("R", (("R", ()),)),)),)
    for half in ("00", "01"):
        k = half + "00" + slot + state + first + mark
        assert erase(at(x, k)) == p.M
        x = put(x, k, prefix(z, at(x, k)))

    k = slot + state + tail
    left = steps(x, "0", "", k, k)
    right = put(fresh(p.field(0, "slot")), slot,
                put(x, state, emit(at(x, state))))
    assert erase(left) == erase(right) == p.field(0, app(r, r, box(pair(p.P, C))))
    assert len(occurrences(left)) == 6 and occurrences(left) == occurrences(right)
    print("6 literal P marks agree at the submitted endpoint")
    for costs in ((3, 13), (13, 43), (43, 135)):
        left = put(left, k, emit(at(left, k)))
        right = put(right, k, emit(at(right, k)))
        assert erase(left) == erase(right)
        a, b = occurrences(left), occurrences(right)
        site = k + first
        assert a.keys() == b.keys() and (size(a[site]), size(b[site])) == costs
        print("new occurrence, left and right entry counts", *costs)
        k += tail


if __name__ == "__main__":
    assert __debug__
    seeds()
    later_copy()
