"""Finite beta check for notes/resolution/supply-windows.md, Python 3.12.

The controller reduces on its actual syntax. No numeric transition is used
for evaluation. A lone free variable @ marks the uninterpreted protected
payload. All supplies are at the weak head, so they have no free local
names and substitution under binders is literal. Run without -O.
"""

from functools import cache


def app(f, *args):
    for x in args:
        f = ("app", f, x)
    return f


def lam(names, body):
    for x in reversed(names):
        body = ("lam", x, body)
    return body


I = lam("x", "x")
bits = (lam("xy", "x"), lam("xy", "y"))
empty = lam("ec", "e")


def push(b, tail):
    return lam("ec", app("c", bits[b], tail))


def wrap(w):
    return lam("a", app("a", w))


def resume(names, stack, parity, rest):
    return lam(names, app("d", "d", stack, bits[parity], rest, wrap("w"), "d"))


def digit(b, p):
    s = push(b ^ p, push(1 ^ b ^ p, "T"))
    return resume("i" * b + "tTwd", s, p, "t")


def dispatch(b):
    return lam("tp", app("p", digit(b, 0), digit(b, 1), *([I] * b), "t"))


D = lam("dTpr", app("r", "E", "B", "p", "T"))
E = lam("p", app("p", resume("Twd", empty, 1, "T"), resume("Twd", empty, 0, "T")))
B = lam("b", app("b", dispatch(0), dispatch(1)))


@cache
def replace(t, x, u):
    if isinstance(t, str):
        return u if x == t else t
    kind, a, b = t
    if kind == "lam":
        return t if a == x else lam(a, replace(b, x, u))
    return app(replace(a, x, u), replace(b, x, u))


D = replace(replace(D, "E", E), "B", B)


@cache
def inspect(t):
    if isinstance(t, str):
        return frozenset([t]), int(t == "@"), 0
    kind, a, b = t
    fv, marked, red = inspect(b)
    if kind == "lam":
        return fv - {a}, marked, red
    fv2, m2, r2 = inspect(a)
    return fv | fv2, marked + m2, red + r2 + (isinstance(a, tuple) and a[0] == "lam")


def step(t):
    """Check all sites, contract the head redex and read the result mark."""
    assert inspect(t) == ({"@"}, 1, 1)
    args = []
    while isinstance(t, tuple) and t[0] == "app":
        _, t, a = t
        args.append(a)
    assert t[0] == "lam"
    u = args.pop()
    assert inspect(u)[0] <= {"@"}
    v = replace(t[2], t[1], u)
    assert isinstance(v, tuple)
    return app(v, *reversed(args)), int(v[0] == "lam")


def run():
    u = app(D, D, empty, bits[0], push(1, empty), "@", D)
    marks, word = [], []
    while len(word) < 127:
        u, value = step(u)
        marks.append(value)
        if marks[-7:] == [0] + [1]*5 + [0]:
            word.append(0)
        elif marks[-8:] == [0] + [1]*6 + [0]:
            word.append(1)
    assert word == [k.bit_count() % 2 for k in range(1, len(word)+1)]
    assert len(marks) == 17*127 + sum(word) + 12*6
    for d in range(1, len(marks)):
        length = 2*d + 37
        if d + length > len(marks):
            break
        streak = 0
        for i in range(len(marks)-d):
            streak = streak+1 if marks[i] == marks[i+d] else 0
            assert streak < length
    print(len(marks), "head steps,", len(word), "markers,", sum(word), "ones")
    print("first 32 markers", "".join(map(str, word[:32])))


if __name__ == "__main__":
    run()
