"""Finite checks for ranked-paths.md. Python 3.12 without -O.

Type annotations are erased before all beta tests. E represents an
arbitrary closed enumerator. Only @, E, A and H may be free in substitution
arguments. Check the syntax of the nine word rules and both list
expansions, independently of the type assignment.
"""
from collections import Counter
from functools import cache

from supply_windows import I, app, inspect, lam, replace

edges = {}


def arrows(name, args, result):
    for i, tag in enumerate(args):
        edges[name + "." * i] = (
            tag.lstrip("+"), name + "." * (i + 1) if i + 1 < len(args) else result,
            tag.startswith("+"),
        )


arrows("tag", ["+o"], "r")
arrows("pair", ["+r", "+r"], "r")
arrows("next", ["N"], "r")
arrows("N", ["r", "next"], "r")
arrows("out", ["tag", "pair"], "r")
arrows("F", ["F", "G", "tag", "pair", "N", "+r", "+r"], "r")
arrows("G", ["F", "G", "tag", "pair", "N"], "r")
arrows("J", ["+o"], "out")
arrows("B", ["+o"], "o")
arrows("U", ["+out"], "o")
arrows("Z", ["Z"], "B")
arrows("Y", ["Y"], "U")
arrows("S", ["B"] * 9, "B")
arrows("W", ["W", "S"], "B")


@cache
def height(t):
    if t in ("r", "o"):
        return 0
    return 1 + height(edges[t][1])


def abstraction(t, names, body):
    assert len(names) <= height(t)
    for i in reversed(range(len(names))):
        body = ("lam", (names[i], t + "." * i), body)
    return body


def raw(t):
    return "raw", t, None


def check(t, env):
    """Infer exact type and multiset of occurrences of linear names."""
    if isinstance(t, str):
        typ, linear = env[t]
        return typ, Counter(t) if linear else Counter()
    k, m, n = t
    if k == "raw":
        for x in inspect(m)[0]:
            assert not env[x][1], ("unclean data", x)
        return "o", Counter()
    if k == "lam":
        x, f = m
        arg, result, linear = edges[f]
        assert x not in env or not env[x][1]
        typ, uses = check(n, env | {x: (arg, linear)})
        assert typ == result, (x, typ, result)
        assert uses.pop(x, 0) == int(linear), ("usage", x)
        return f, uses
    assert k == "app"
    f, left = check(m, env)
    a, right = check(n, env)
    arg, result, linear = edges[f]
    assert a == arg, (f, a, arg)
    assert linear or not right, ("duplication", f, right)
    return result, left + right


def erase(t):
    if isinstance(t, str):
        return t
    k, m, n = t
    if k == "raw":
        return m
    if k == "lam":
        return lam(m[0], erase(n))
    assert k == "app"
    return app(erase(m), erase(n))


def succ(t):
    return abstraction("N", "xy", app("y", t))


def tail(i):
    return app("q", "p", "q", "a", "h", i)


def stage(i, w, v):
    return app("p", "p", "q", "a", "h", i, w, v)


def block(i, w):
    return stage(i, w, tail(i))


o = abstraction("N", "xy", "x")
u = succ("t")
f = abstraction("F", "pqahtwv", stage(
    "t", app("a", raw(app("E", "t"))), app("h", block(u, "w"), "v")))
g = abstraction("G", "pqaht", app(
    "h", block(u, app("a", raw(I))), tail("t")))
J = abstraction("J", "z", abstraction(
    "out", "ah", app(f, f, g, "a", "h", o, app("a", "z"),
                     app(g, f, g, "a", "h", o))))


def omega(t):
    d = abstraction(t, "x", app("x", "x"))
    return app(d, d)


Z = omega("Z")
letters = "012345678"


def node(d, i, j=0):
    return app(d, d, abstraction("S", letters, letters[3 * (i % 3) + j]))


def rule(d, i, j, v):
    left, right = node(d, i, 1), node(d, i, 2)
    following = node(d, i + 1)
    if j == 0:
        return app(left, app(right, v))
    if j == 2:
        return app(right, app(following, v))
    q = [node(d, 0), abstraction("B", "b", app(Z, app(Z, "b"))),
         abstraction("B", "b", app(omega("Y"), app(J, app(Z, "b"))))][i]
    return app(following, app(q, app(left, v)))


W = abstraction("W", "dj", app("j", *[
    abstraction("B", "V", rule("d", i, j, "V"))
    for i in range(3) for j in range(3)]))
C = node(W, 0)
Ab = app(Z, app(C, app(C, app(Z, "@"))))


def steps(t, target, keep=True):
    # Every name is a single character. No binder in a test has a
    # name in the following set. This permits literal substitution.
    free = {"E", "@", "A", "H"}
    for n in range(256):
        if t == target:
            return n
        if keep:
            assert t[0] == "app" and t[2] == "@"
        args = []
        while isinstance(t, tuple) and t[0] == "app":
            args.append(t[2])
            t = t[1]
        assert t[0] == "lam" and t[1] not in free
        arg = args.pop()
        assert inspect(arg)[0] <= free
        t = app(replace(t[2], t[1], arg), *reversed(args))
    raise AssertionError("target not reached")


def run():
    assert __debug__
    for arg, target, _ in edges.values():
        assert arg in edges or arg in ("o", "r")
        assert target in edges or target in ("o", "r")
    print("types", len(edges) + 2, "bound", max(map(height, edges)))
    env = {"E": ("o", False), "@": ("o", True)}
    assert check(Ab, env) == ("o", Counter("@"))
    assert check(J, env) == ("J", Counter())
    assert inspect(erase(Ab))[:2] == ({"E", "@"}, 1)
    print("A(@) checked, one marked occurrence")
    for i in range(3):
        print("word", i, *[
            steps(app(erase(node(W, i, j)), "@"), erase(rule(W, i, j, "@")))
            for j in range(3)])

    def head(i, x, v=None):
        def back(t):
            return app(g, f, g, "a", "h", t)
        return app(f, f, g, "a", "h", i, app("a", x), v or back(i))

    def rename(t):
        return replace(replace(erase(t), "a", "A"), "h", "H")

    i = o
    for _ in range(5):
        j = succ(i)
        b = app(g, f, g, "a", "h", i)
        y = head(i, raw(app("E", erase(i))), app("h", head(j, "@"), b))
        z = app("h", head(j, raw(I)), b)
        print("list", steps(rename(head(i, "@")), rename(y), False),
              steps(rename(b), rename(z), False))
        i = j

    for r in (0, 1, 10, 64):
        # The two lists of inert binders may shadow themselves.
        D = lam("dqt" + "e" * r + "wxy" + "e" * r, app("q", I))
        def probe(t):
            return lam("x", app("x", D, "E", t, *([I] * r), app("x", "x")))
        a, b = probe(I), probe(lam("xy", "x"))
        assert inspect(a) == inspect(b) == ({"E"}, 0, 0)
        first = app(b, D, "E", I, *([I] * r), app(b, b))
        assert steps(app(a, b), first, False) == 1
        # The fill with a free code leaves a literal E I at the head.
        n = steps(first, app("E", I, app(b, b)), False)
        assert n == 7 + 2 * r
        print("probe", r, n + 1)


if __name__ == "__main__":
    run()
