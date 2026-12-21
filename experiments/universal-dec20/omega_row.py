"""Bounded controls for the Ω classifier. No proof search or equality oracle.

Decode the selected SKI tag with the unshared closure machine. Check addresses
again by replacing single tag nodes. The separate beta paths use named replay.
"""
from collections import Counter

from cuts import D, I, O, app, lam, redexes
from one_state import cells, early, head, orbit
from recurrent import count, fire, pack, pi
from replay import graft, nodes, shift
from self_row import A, code, scan, send, ski
from state_calls import Calls, leaf

tests = Counter()
K, R = pi(2, 0), pi(2, 1)
LIT = (O, I)


def machine():
    # Order: f,p,b,m. b stores the word and the raw payload.
    return lam(4, send(2, pack(cells([LIT, 0], (1, K)), (3, (1, R)))))


def tag(r):
    return code((ski(machine()), r))


def probe(p, x, m):
    s = send(p, x)
    return app(s, s, m)


def driver(g):
    return lam(2, (shift(g, 2), app(0, app(1, 1, app(0, I, I)), 0)))


def demands():
    p = tag("I")
    assert not list(redexes(p))
    t = probe(p, -1, -2)
    seen = scan(t, "display")
    # s occurs twice. Each tag node must be seen at one of its two sites.
    required = set(nodes(send(p, -1))) - {(0, 1)}
    assert required == {v[2:] for v in seen if len(v) >= 2}
    for path in required:
        s = graft(send(p, -1), path, -3)
        r, _ = Calls().wh(leaf(app(s, s, -2)))
        assert r == -3, path
        tests["demanded"] += 1
    # The payload and last operand may both be divergent.
    assert Calls().wh(leaf(probe(p, O, O)))[0] == "binder"
    # Applying e I I inside the driver really forces both copies of I.
    t = app(driver(-1), I, I)
    r, args = Calls().wh(leaf(t))
    assert r == -1 and len(args) == 1
    assert Calls().reify(args[0]) == I
    for p0 in ((0, 1), (1,)):
        for path in nodes(I):
            m = Calls()
            r, args = m.wh(leaf(graft(t, p0+path, -2)))
            assert r == -1 and len(args) == 1
            r, _ = m.wh(args[0])
            assert r == -2
            tests["marker_demands"] += 1


def decode(r, x, expected):
    p = tag(r)
    m = Calls()
    t = probe(p, pack(-2, x), -3)
    v, args = m.wh(leaf(t), [leaf(-1)])
    assert v == -1 and len(args) == 3
    assert m.reify(args[0]) == A and m.reify(args[1]) == p

    def proj(obj, op):
        binder, a = m.wh(obj, [leaf(-4)])
        assert binder == -4 and len(a) == 2
        return a[op]

    payload = args[2]
    first = proj(payload, 0)
    # Check that the first guard exposes delta applied to delta, then I.
    # Inspect the operator and its two operands before the stutter.
    guard = proj(first, 0)
    tail = proj(first, 1)
    assert m.reify(proj(tail, 0)) == -3 and m.reify(proj(tail, 1)) == -2
    assert m.reify(proj(payload, 1)) == expected
    stack = []
    for _ in range(26):
        t, env, pos = guard
        if isinstance(t, int):
            assert t >= 0
            guard = env[t]
        elif len(t) == 2:
            stack.append((t[1], env, pos+"1"))
            guard = (t[0], env, pos+"0")
        else:
            guard = (t[0], (stack.pop(),)+env, pos+"0")
    assert [m.reify(c) for c in (guard, *reversed(stack))] == [D, D, I]
    tests["decoded"] += 1


def paths():
    for g in (0, O, (O, O), I, K, (O, I)):
        b = driver(g)
        assert head(head(app(b, I, I), (), 2), (1,), 6) == (g, I)
        # Exact calls under and outside the binder.
        s = I
        assert head(app(b, s, b), (), 2) == (g, app(b, app(s, s, app(b, I, I)), b))
        tests["driver"] += 1
        w = orbit([LIT, (g, I)])
        assert early(w, 2, 0) == 0 and early(w, 1, 3) is None
        tests["double"] += 1
    w = orbit([LIT])
    assert early(w, 1, 0) == 0 and early(w, 2, 3) is None
    one = fire(w, ())
    assert fire(one, (0, 1)) == cells([LIT, LIT], w)
    # Width one with the same letter does not determine the half.
    # The second projection of b I reduces to I I. Its open spelling
    # inside the half has a free head after the half binder is opened.
    b = (pack((O, app(0, I, R)), (0, 0)),)
    assert b != w[0] and early((b, b), 1, 0) == 0
    v = fire((b, b), ())
    assert head(v, (0, 0, 1, 1), 5) == cells([LIT], (b, b))
    tests["impostor"] += 1


if __name__ == "__main__":
    demands()
    paths()
    for x in (D, I, K, -5):
        decode("I", x, x)
        decode(ski((I,)), x, I)
        decode(ski((K,)), x, K)
    print(dict(sorted(tests.items())), count["named"])
