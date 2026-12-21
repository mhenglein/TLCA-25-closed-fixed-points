"""Finite controls for §§189–192. Exhausted bounds are UNKNOWN.

The normal driver, SKI traversal, Ω, δ and sample words are literal.
Use the second projection as a test program and a one-field tuple in
place of J. This checks no enumerator or contraction theorem.
"""
from collections import Counter
from itertools import product

from cuts import D, I, O, app, lam, redexes
from omega_row import K, LIT, R, driver
from one_state import head
from positive_row import shared
from recurrent import count, fire, pack, pi
from replay import at, nodes
from self_row import GET, code, send, ski
from state_calls import Calls, leaf

tests = Counter()
J = lam(1, pack(0))
Q = lam(2, (1, R))
KAP = pack(LIT, (J, I))


def word(xs, w):
    for x in reversed(xs):
        w = app(O, x, w)
    return w


def loop(xs):
    # All letters here are closed.
    d = (word(xs, (0, 0)),)
    y = (d, d)
    assert fire(y, ()) == word(xs, y)
    return y


def table():
    # Order f,p,z,m. The first parameter is ignored.
    v, w = (1, K), (1, R)
    b = pack(0, (J, app(Q, v, w)))
    h = lam(4, send(2, pack(v, word([KAP, b], w))))
    return code((ski(h), "I"))


def proj(m, c, i):
    h, args = m.wh(c, (leaf(-1),))
    assert h == -1 and len(args) == 2
    return args[i]


def pending(m, c, nargs):
    # Stop on the head walk and certify both halves of δ δ by
    # reduction, leaving all other pending operands unevaluated.
    stack = []
    pos_count = Counter()
    for _ in range(50000):
        t, env, pos = c
        if isinstance(t, int):
            assert t >= 0
            c = env[t]
        elif len(t) == 2:
            stack.append((t[1], env, pos+"1"))
            c = t[0], env, pos+"0"
        else:
            if len(stack) == nargs+1:
                pos_count[pos] += 1
                if pos_count[pos] >= 5:
                    # The repeated program counter is only a hint.
                    # Test the candidate apart from the main fuel budget.
                    probe = Calls()
                    probe.fuel = 5000
                    try:
                        ok = probe.reify(c) == probe.reify(stack[-1]) == D
                    except RuntimeError as err:
                        if not str(err).startswith("UNKNOWN:"):
                            raise
                        ok = False  # no certificate at this stop
                    if ok:
                        tests["pending"] += 1
                        return stack[-2::-1]
            assert stack
            c = t[0], (stack.pop(),)+env, pos+"0"
    raise RuntimeError("UNKNOWN: pending operand cap")


def calls():
    p = table()
    assert not list(redexes(p))
    for x, i, g, k in product((I, K, R, D), (0, 1), (O, (O, O)), (1, 2)):
        v = pack(pi(2, i), x)
        w = loop([KAP]*k)
        s = send(p, pack(v, w))
        y = app(s, s, app(driver(g), I, I))
        assert shared(app(y, GET, K)) == v
        m = Calls()
        h, args = m.wh(leaf(y), (leaf(-2),))
        assert h == -2 and len(args) == 3 and m.reify(args[1]) == p
        assert m.reify(proj(m, args[2], 0)) == v
        w1 = proj(m, args[2], 1)
        for j in range(4):
            letter, w1 = pending(m, w1, 2)
            assert m.reify(proj(m, letter, 1)) == pack(x if j == 1 else I)
            first = proj(m, letter, 0)
            if j == 1 and g != O:
                before, last = pending(m, first, 2)
                assert pending(m, before, 0) == []
            else:
                last, = pending(m, first, 1)
            assert m.reify(last) == I
            tests["letters"] += 1
        tests["calls"] += 1



def half_width(u):
    if not isinstance(u, tuple) or len(u) != 1:
        return None
    d, t = 0, u[0]
    while isinstance(t, tuple) and len(t) == 2 and isinstance(t[0], tuple) \
            and len(t[0]) == 2 and t[0][0] == O:
        t = t[1]
        d += 1
    return d if d > 0 and t == (0, 0) else None


def displays():
    first = (O, KAP)
    star = loop([KAP])
    for n in range(1, 5):
        for labels in ([KAP]*n, [I]+[KAP]*(n-1)):
            y = loop(labels)
            for i in range(5):
                p = (1,)*(n*i)
                a, b = at(y, p)
                assert half_width(a) == half_width(b) == n
                y = fire(y, p)
                assert y == word(labels*(i+1), (a, b))
                tests["one" if n == 1 else "long"] += 1
    # A head step in the operator can expose another naked redex.
    for n in (1, 2):
        a, b = loop([KAP]*n)
        t = ((I, a), (I, b))
        t = fire(t, (0,))
        assert half_width(t[0]) == n and half_width(t[1]) is None
        assert fire(t, (1,)) == (a, b)
        tests["late"] += 1
    # Failure at a particular naked stop can coexist with a deeper display.
    c = (app(O, KAP, (0, star)),)
    assert half_width(first) is None
    assert fire((c, first), ()) == word([KAP]*2, star)
    # Here B is a binder but the next installed operator N(B) is Ω κ.
    c2 = (app(O, KAP, (0, first)),)
    t = fire((c2, c), ())
    assert fire(t, (1,)) == word([KAP]*3, star)
    # The next operand has a separate, unchanged ancestry.
    tail = (I, star)
    t = ((I, first), tail)
    assert fire(t, (0,)) == (first, tail)
    assert head(fire(t, (0,)), (1,), 1) == (first, star)
    tests["pending_controls"] += 3


def placements():
    star = loop([KAP])
    first = (O, KAP)
    for i in range(7):
        y = word([KAP]*i, star)
        # Exact right prefixes and the width-one terminal.
        assert fire(y, (1,)*i) == word([KAP]*(i+1), star)
        assert [p for p in nodes(y) if at(y, p) == star] == [(1,)*i]
        # An alternative first field would be unsafe in BOTH halves.
        visible = {(1,)*j+(0,) for j in range(i)}
        hidden = {(1,)*i+(b, 0, 0) for b in (0, 1)}
        assert {p for p in nodes(y) if at(y, p) == first} == visible | hidden
        tests["hidden_control"] += len(hidden)
        for x in (I, O, first, star):
            raw = (O, lam(2, (J, x)))
            assert not any(at(y, p) == raw for p in nodes(y))
            # A copy inside the protected argument must not be counted
            # as a visible bare field in a surrounding abstraction.
            sites = {p for p in nodes(raw) if at(raw, p) in (raw, star)}
            assert sites == ({(), (1, 0, 0, 1)} if x == star else {()})
            # Neither a two-layer mark nor a fake second field can
            # coincide with the extra pending prefix in these letters.
            for t in (raw, y):
                for p in nodes(t):
                    u = at(t, p)
                    if isinstance(u, tuple) and len(u) == 2 and u[0] == O:
                        assert not (isinstance(u[1], tuple) and len(u[1]) == 2
                                    and u[1][0] == O)
            tests["placements"] += 1


if __name__ == "__main__":
    calls()
    displays()
    placements()
    tests.update(count)
    print(dict(sorted(tests.items())))
