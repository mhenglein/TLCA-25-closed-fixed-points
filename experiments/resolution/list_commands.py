"""Direct controls for list-commands.md. Python 3.12 with assertions enabled.

Use the project's unlabelled beta contraction, including under binders.
These finite examples check the returning expression and command arities.
They do not construct the self-referential wait or count solutions.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from heights import app, bind, fill, pair, I, K, J, OMEGA
from walk_words import contract, kind, positions, redexes


def selector(i):
    return bind("v", app("v", *([J] * i), K))


def typed_list(n):
    v = I
    for j in reversed(range(n)):
        v = pair(app("x", selector(j)), v)
    return v


def decoder(i, m, extra):
    """The first list demand happens after i full cells."""
    assert 0 <= i < m
    v = I
    for j in reversed(range(i + 1, m)):
        v = pair(app("x", selector(j)), v)
    arg = selector(i)
    if extra:
        # All three names used here become bound in the program.
        # Erased data refer to a selector input, the original argument
        # and the continuation which will be supplied at this cell.
        dead = app(OMEGA, "p", "x", "k")
        choices = [app("n", K if j == i else J, dead)
                   for j in range(i + 1)]
        arg = bind("p", app("n", app("p", *choices), dead))
    payload = app("x", arg)
    if extra:
        payload = app("n", payload, app(OMEGA, "k"))
    v = app("n", bind("k", app("k", payload, v)), I)
    for j in reversed(range(i)):
        v = pair(app("x", selector(j)), v)
    return bind("n x", v)


def spine(t):
    xs = []
    while kind(t) == "a":
        t, x = t
        xs.append(x)
    return t, list(reversed(xs))


def instantiate(t, env):
    """Simultaneous substitution of locally closed terms, fresh names allowed."""
    if not isinstance(t, tuple):
        return env.get(t, t)
    return tuple(instantiate(child, env) for child in t)


def until(t, stop, limit=200):
    script = []
    for _ in range(limit):
        f, xs = spine(t)
        if f == stop:
            return xs, script
        if f == "n":
            # Expose only the command at the head, keeping its arguments.
            assert xs
            t = app(K, *xs)
            script.append(("command", len(xs)))
        else:
            assert kind(f) == "l" and xs
            t = contract(t, "0" * (len(xs) - 1))
            script.append(("beta", len(xs)))
    raise AssertionError("script exceeded the test limit")


def replay(t, script):
    """Compare every step with ordinary evaluation at the long command."""
    concrete = fill(t, "n", K)
    for op, size in script:
        f, xs = spine(t)
        assert len(xs) == size
        if op == "command":
            assert f == "n"
            t = app(K, *xs)
        else:
            addr = "0" * (size - 1)
            assert kind(f) == "l"
            t = contract(t, addr)
            concrete = contract(concrete, addr)
        assert fill(t, "n", K) == concrete
    return t


def normal(t):
    for _ in range(500):
        steps = redexes(t)
        if not steps:
            return t
        t = contract(t, steps[0])
    raise AssertionError("no normal form in the test budget")


def check(i, m, extra):
    r = decoder(i, m, extra)
    assert not any(isinstance(x, str) for _, x in positions(r))
    assert normal(app(r, K, "x")) == typed_list(m)
    assert normal(app(r, J, "x")) == typed_list(i)

    # Extract the literal selector with a fresh continuation per cell.
    hs = [f"h{j}" for j in range(i + 1)]
    t = app(r, "n", "x")
    for j, h in enumerate(hs):
        (u, t), path = until(app(t, h), h)
        assert any(op == "command" for op, _ in path) == (j == i)
    (sel,), _ = until(u, "x")
    assert normal(fill(sel, "n", K)) == selector(i)

    # Give the old selector a different input from the recursive call.
    old = {"x": "w", **{h: "z" + h for h in hs}}
    sel0 = instantiate(sel, old)
    arg = app(r, "n", "x")
    choices, _ = until(app(sel0, "p"), "p")
    assert len(choices) == len(hs)
    new = {h: fill(c, "p", arg) for h, c in zip(hs, choices, strict=True)}
    want = instantiate(sel, new)
    for j, c in enumerate(choices):
        _, path = until(app(c, "a", "b"), "a" if j == i else "b")
        assert replay(app(c, "a", "b"), path) == ("a" if j == i else "b")

    source = app(sel0, arg)
    (actual,), path = until(source, "x")
    assert actual == want
    assert replay(source, path) == app("x", want)
    for x, w, z in [(I, K, OMEGA), (OMEGA, J, K), (J, OMEGA, I)]:
        env = {"x": x, "w": w, **{old[h]: z for h in hs}}
        assert replay(instantiate(source, env), path) == app(x, instantiate(want, env))

    demands = [k for op, k in path if op == "command"]
    assert demands and min(demands) > 0
    assert extra == (len(demands) > 1)
    if extra:
        assert fill(want, "n", K) != want
    d = len(path) - len(demands)
    print(f"{i} to {m}, extra={extra}, beta={d}, command arities={demands}")
    return d


def guarded(d):
    # Q = r = I, T = Omega for this syntax check only.
    # Decoding D0 I exposes the literal I Omega after three steps.
    half = OMEGA[0]
    c0 = bind("a", I)
    d0 = bind("a", app("a", I, app("a", half, half)))
    c = 5 + 1 + 3
    g = 3 * (d + c) + 1
    gates = [I] * g
    rec = app("s", *gates, "s", "c", "f", "t")
    u = bind("s c f t z", app(app("c", I), app("z", app("f", I, rec))))
    n = u
    for _ in gates:
        n = (n,)
    assert not redexes(n) and not redexes(c0) and not redexes(d0)
    for tag in K, J:
        s = K
        for _ in gates:
            s = (I, s)
        call = app(n, *gates, n, c0, d0, tag)
        term = app(call, s)
        for left in reversed(range(1, g + 1)):
            head, args = spine(term)
            assert kind(head) == "l" and args[-2] == tag
            assert len(args) == left + 5
            addr = "0" * (len(args) - 1)
            # One guard and one selector contraction in each round.
            together = contract(contract(term, addr), "1")
            assert together == contract(contract(term, "1"), addr)
            term = together
        assert term == app(u, n, c0, d0, tag, K)
        for i in reversed(range(5)):
            term = contract(term, "0" * i)
        assert term == app(app(c0, I), app(K, app(app(d0, I), call)))
        for addr in ["0", "110", "1100", "11010"]:
            term = contract(term, addr)
        assert term == app(I, app(K, app(app(I, OMEGA), call)))
    print(f"guards={g}, simultaneous selector steps={g}, reset={c}, tags=2")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    lengths = [(0, 1), (0, 3), (1, 2), (2, 5), (5, 6)]
    guarded(max(check(i, m, extra) for i, m in lengths for extra in [False, True]))
