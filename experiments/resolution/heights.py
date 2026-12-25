"""Direct beta checks for the prints and literal bottom in heights.md.

Use Python 3.12 without -O. These are finite programs, including a
two-output Scott case, not an enumeration of fixed-point certificates.
"""

from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from walk_words import contract, kind, lift, positions, redexes, subst


def app(head, *args):
    for arg in args:
        head = (head, arg)
    return head


def replace(t, x, f, d=0):
    if not isinstance(t, tuple):
        return f(d) if t == x else t
    return tuple(replace(u, x, f, d + (len(t) == 1)) for u in t)


def bind(names, t):
    for name in reversed(names.split()):
        t = (replace(t, name, lambda d: d),)
    return t


def fill(t, x, v):
    return replace(t, x, lambda d: lift(v, d))


def box(t):
    return ((lift(t, 2),),)


def pair(c, x):
    return bind("h", app("h", c, x))


I = (0,)
K = ((1,),)
J = ((0,),)
D = ((0, 0),)
OMEGA = (D, D)
E = bind("f g", app("f", K, K, app("g", K, K)))
A = bind("f g", app("i", "f", "g"))
L = bind("f x", app("f", K, K, box("x")))
counts = Counter()


def two(t):
    return kind(t) == "l" and kind(t[0]) == "l"


def step(t, pos, label):
    red = t
    for bit in pos:
        red = red[int(bit)]
    assert kind(red) == "a" and kind(red[0]) == "l"
    assert two(red[0]) or two(red[1])
    counts[label] += 1
    return contract(t, pos)


def first(t):
    if kind(t) == "a" and kind(t[0]) == "l":
        return ""
    if isinstance(t, tuple):
        for i, subterm in enumerate(t):
            r = first(subterm)
            if r is not None:
                return str(i) + r
    return None


def normalize(t, label):
    for _ in range(5000):
        pos = first(t)
        if pos is None:
            return t
        t = step(t, pos, label)
    raise AssertionError("normalization cap")


def translate(t):
    if kind(t) == "l":
        return (translate(t[0]),)
    if kind(t) == "a":
        return (translate(t[0]), box(translate(t[1])))
    return app(t, K, K)


def quote(t, d=0):
    if kind(t) == "l":
        return (d, (quote(t[0], d + 1),))
    if kind(t) == "a":
        return app(d + 1, quote(t[0], d), quote(t[1], d))
    assert 0 <= t < d
    return t


def code(t):
    return ((quote(t),),)


def guard(t, head):
    if kind(t) == "l":
        return (guard(t[0], lift(head, 1)),)
    if kind(t) == "a":
        return app(head, box(guard(t[0], head)), box(guard(t[1], head)))
    return t


def restore(t, original, label, index=None):
    """Stop at the exact term, even if it is an application redex."""
    if kind(original) == "l":
        assert kind(t) == "l"
        t = (restore(t[0], original[0], label, index),)
    elif kind(original) == "a":
        head = normalize(t[0][0], label)
        assert head == E
        t = app(head, t[0][1], t[1])
        for r in ("0", "", "00", "0", "10", "1"):
            t = step(t, r, label)
        t = tuple(restore(u, v, label, index) for u, v in zip(t, original))
    else:
        assert t == (index if original == "t" else original)
    return t


def numeral(n):
    v = K
    for _ in range(n):
        v = (((0, v),),)
    return v


def level(n):
    return pair(E, translate(numeral(n)))


def successor(t):
    return pair(E, bind("e c", app("c", K, K, box(app(t, J)))))


def program(u, v):
    controller = bind("n", app("n", code(u), bind("m", code(v))))
    run = app(translate(controller), box(app("t", J)), box(A), box(L))
    answer = app(bind("i", run), E)
    raw = guard(answer, app("t", K))
    assert not redexes(raw)
    return raw, answer


def check_print(u, v):
    raw, answer = program(u, v)
    index = level(0)
    for n in range(4):
        assert normalize(index, "index") == level(n)
        assert not redexes(level(n))
        t = fill(raw, "t", index)
        # Replacing the level parameter is done before the free path.
        # Restore the shell with this unnormalized index as an atom.
        target = fill(answer, "t", index)
        p = restore(t, answer, "shell", index)
        assert p == target
        function = normalize(p[0], "controller")
        w = u if n == 0 else v
        assert function == bind("i", guard(w, "i"))
        final = step((function, p[1]), "", "deliver")
        assert final == guard(w, E)
        assert restore(final, w, "deliver") == w
        counts["prints"] += 1
        index = successor(index)


def develop(t):
    if kind(t) == "l":
        return (develop(t[0]),)
    if kind(t) == "a":
        a, b = map(develop, t)
        return subst(a[0], b) if kind(t[0]) == "l" else (a, b)
    return t


def list_body(c, x):
    # Finite stand-in with a normal filler, real five/three head supplies.
    a, f, g, t, y, z = "a", "f", "g", "t", "y", "z"
    s = successor(t)
    raw = guard(I, app(t, K))
    child = app(f, f, g, s, y, app(g, f, g, s))
    front = bind("f g t y z", app(f, f, g, t, (a, raw), (child, z)))
    back = bind("f g t", app(f, f, g, s, (a, raw), app(g, f, g, s), app(g, f, g, t)))
    initial = level(0)
    tail = app(back, front, back, initial)
    return bind("a", app(front, front, back, initial, (a, pair(c, x)), tail))


def protect(t):
    if kind(t) == "l":
        return (protect(t[0]),)
    if kind(t) == "a":
        return app("j", protect(t[0]), protect(t[1]))
    return t


def check_bottom():
    # Use K only as a finite key, without any saturation property.
    field = list_body(K, "old")
    old = fill(protect(field), "old", ("s", "s"))
    decoder = bind("j r s t u", app("j", D, D, protect(K), old))
    m = bind("i l d", "d")
    half = bind("x", app("x", m, "x", decoder, I, ("x", "x")))
    assert not redexes(half) and not two(half)
    p = (half, half)
    times = [p]
    for _ in range(8):
        times.append(develop(times[-1]))
    f = app(OMEGA, K, field)
    # The newly supplied self-application survives the eighth round.
    g = fill(develop(f), "old", p)
    wrong = develop(fill(f, "old", p))
    assert wrong != g
    assert times[-1] == app(box(g), decoder, I, times[7])
    h = contract(contract(times[-1], "00"), "0")
    assert h == app(g, times[7])
    assert h != app(wrong, times[7])
    assert len([r for r, u in positions(develop(f)) if u == "old"]) == 1
    counts["eighth round size"] = sum(1 for _ in positions(times[-1]))


def controls():
    assert not two(I) and not two(D)
    assert not redexes(successor("t"))
    for v in [I, D, OMEGA, (K, OMEGA), bind("x", app("x", bind("y", app("x", "y"))))]:
        check_print(I, pair(K, v))
    check_bottom()
    print("PASS", dict(sorted(counts.items())))


if __name__ == "__main__":
    controls()
