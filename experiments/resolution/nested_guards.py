"""Finite syntax tests for nested-guards.md section 7. Run with Python 3.12.

The closed enumerator's normal code is a parameter. Use a fresh free
symbol for that code and keep the marked operand @ free. All beta steps
are weak head steps with no other free names in a substituted operand.
"""

from supply_windows import I, app, inspect, lam, replace

delta = lam("x", app("x", "x"))
D = lam("dqavwb", app("q", I))
keys = [lam("clr", name) for name in "clr"]
zero = lam("ab", "a")


def succ(t):
    return lam("ab", app("b", t))


def Z(j):
    return app(j, delta, delta)


def letter(d, j, index, k):
    return app(j, d, d, j, index, keys[k])


def A(d, j, x):
    c = letter(d, j, zero, 0)
    return app(Z(j), app(c, app(c, app(Z(j), x))))


def G(d, j):
    return lam("yb", A(d, j, app("y", app("y", A(d, j, "b")))))


def Q(d):
    return lam("u", G(d, "u"))


def half(d, t):
    return lam("x", app("x", D, Q(d), t, app("x", "x")))


def call(d, t):
    v = half(d, t)
    return app(v, v)


def tag(j, n):
    return app(j, "E", j, n)


def selector(d, j, i):
    v = half(d, tag(j, "n"))
    u = app(j, v, v)
    do_call = lam("nw", app(Z(j), app(u, app(Z(j), "w"))))
    do_id = lam("w", app(Z(j), app(Z(j), "w")))
    return app(i, letter(d, j, zero, 0), lam("h", app("h", do_id, do_call)))


def generator():
    c, l, r = (letter("d", "j", "i", k) for k in range(3))
    following = letter("d", "j", succ("i"), 0)
    instruction = selector("d", "j", "i")
    return lam(
        "djik",
        app(
            "k",
            lam("w", app(l, app(r, "w"))),
            lam("w", app(following, app(instruction, app(l, "w")))),
            lam("w", app(r, app(following, "w"))),
        ),
    )


def steps(source, target, keep=True):
    """Stop only at literal syntax. Test that @ remains the last operand."""
    t = source
    for n in range(64):
        if t == target:
            return n
        if keep:
            assert t[0] == "app" and t[2] == "@"
        pending = []
        while isinstance(t, tuple) and t[0] == "app":
            pending.append(t[2])
            t = t[1]
        assert t[0] == "lam"
        u = pending.pop()
        assert inspect(u)[0] <= {"E", "@"}
        t = app(replace(t[2], t[1], u), *reversed(pending))
    raise AssertionError("target not reached")


def run():
    w = generator()
    assert inspect(w) == ({"E"}, 0, 0)
    assert inspect(Q(w)) == ({"E"}, 0, 0)
    assert steps(app(Q(w), I), G(w, I), False) == 1
    i = zero
    for n in range(12):
        c, l, r = (letter(w, I, i, k) for k in range(3))
        following = letter(w, I, succ(i), 0)
        instr = selector(w, I, i)
        lengths = [
            steps(app(c, "@"), app(l, app(r, "@"))),
            steps(app(l, "@"), app(following, app(instr, app(l, "@")))),
            steps(app(r, "@"), app(r, app(following, "@"))),
        ]
        if n == 0:
            end = app(c, "@")
        elif n == 1:
            end = app(Z(I), app(Z(I), "@"))
        else:
            t = tag(I, prior2)
            v = half(w, t)
            u = call(w, t)
            end = app(Z(I), app(I, v, v, app(Z(I), "@")))
            assert inspect(u) == ({"E"}, 0, 3)
            lengths.append(steps(app(I, v, v, "@"), app(u, "@")))
            lengths.append(steps(app(u, "@"), A(w, I, app(u, app(u, A(w, I, "@"))))))
        lengths.append(steps(app(instr, "@"), end))
        print(n, *lengths)
        if n:
            prior2 = prior
        prior = i
        i = succ(i)


if __name__ == "__main__":
    run()
