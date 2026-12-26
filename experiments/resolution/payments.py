"""Direct parallel beta controls for payments.md (Python 3.12 without -O).

Use the actual five and three list supplies, a normal finite filler and
a reducible test key. The checks do not implement a self-enumerating table.
"""
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from heights import D as DELTA, I, OMEGA, app, bind, fill, list_body, protect
from walk_words import contract, kind, lift, positions, redexes, subst


# The chosen key is a lambda with an internal redex. Use open placeholders
# until the key is protected and both unguarded occurrences are installed.
KEY = bind("z", ("z", (I, I)))
LIST = list_body("key", "slot")
M = bind("i l d", "d")


def delay(n, term):
    for _ in range(n):
        term = (lift(term, 1),)
    return app(term, *([I] * n))


def decoder(n, key=KEY):
    k = delay(n, protect(key))
    code = fill(fill(protect(LIST), "key", k), "slot", ("s", "s"))
    return bind("j r s t u", app("j", DELTA, DELTA, k, code))


D = decoder(0)
B = bind("x", app("x", M, "x", D, I, ("x", "x")))
P = B, B


def candidate(n):
    return app(M, M, M, decoder(n), I, (M, M), B, D, I, P)


Y = candidate(0)


def field(n, old):
    k = delay(n, KEY)
    return attach(k, old, P)


def attach(k, old, terminal):
    state = fill(fill(LIST, "key", k), "slot", old)
    return app(OMEGA, k, state, terminal)


def head(t):
    r = ""
    while kind(t) == "a":
        if kind(t[0]) == "l":
            return r
        t = t[0]
        r += "0"
    raise AssertionError("no head redex")


def round_at(t, marked):
    # All marks refer to the initial tree. Inner work precedes substitution.
    assert marked <= set(redexes(t))

    def go(x, r):
        if kind(x) == "x":
            return x
        y = tuple(go(u, r + str(i)) for i, u in enumerate(x))
        return subst(y[0][0], y[1]) if r in marked else y

    return go(t, "")


def path(x, half, code, terminal):
    for _ in range(4):
        r = head(x)
        yield {r}
        x = contract(x, r)
    # Supply r at the same time as removing the guards inside its operator.
    a = head(x)
    guards = {a + "0" + r for r, u in positions(at(x, a + "0"))
              if kind(u) == "a" and u[0] == I}
    assert len(guards) > 10
    yield guards | {a}
    x = round_at(x, guards | {a})
    yield {head(x)}
    x = contract(x, head(x))
    # The last two supplies advance the old P, leaving the terminal P alone.
    for expected in (terminal, app(half, M, half, code, I, terminal)):
        a = head(x)
        [r] = [r for r, u in positions(at(x, a + "0")) if u == expected]
        marks = {a, a + "0" + r + head(expected)}
        yield marks
        x = round_at(x, marks)


def left(n):
    x = candidate(n)
    steps = list(path(x, B, D, P))
    assert len(steps) == 8
    for marks in steps:
        x = round_at(x, marks)
    assert x == field(n, Y)
    assert x != field(n, P)
    return x


def at(t, r):
    for bit in r:
        t = t[int(bit)]
    return t


def disjoint(t, u):
    # Independent predicate for one round with no nested contractions.
    # Find a set of required marks, or fail.
    if t == u:
        return set()
    if kind(t) == "a" and kind(t[0]) == "l" and contract(t, "") == u:
        return {""}
    assert kind(t) == kind(u) and kind(t) != "x"
    return {str(i) + r for i in range(len(t)) for r in disjoint(t[i], u[i])}


def right(n):
    x = field(2*n, candidate(n))
    for k in reversed(range(n)):
        y = field(n+k, candidate(k))
        changes = disjoint(x, y)
        assert len(changes) == 4
        assert round_at(x, changes) == y
        x = y
    return x


@lru_cache(None)
def one_round(x):
    # Enumerate independently, including contractions under every dummy
    # and inside the key. Used only on the small key terms.
    if kind(x) == "x":
        return {x}
    if kind(x) == "l":
        return {(b,) for b in one_round(x[0])}
    heads, args = map(one_round, x)
    ans = {(f, u) for f in heads for u in args}
    if kind(x[0]) == "l":
        ans.update(subst(f[0], u) for f in heads for u in args)
    return ans


def cost(n):
    # Saturate the small key independently, then search breadth first for
    # the first possible meeting. KEY itself is then reached, so the
    # other arm can idle.
    targets = one_round(KEY)
    assert all(one_round(t) <= targets for t in targets)
    layer = {delay(n, KEY)}
    for _ in range(n):
        assert not layer & targets
        layer = set().union(*(one_round(x) for x in layer))
    assert KEY in layer
    return n


def nested(r):
    # The right arm advances all r levels together. The left arm uses the
    # same eight steps as left(0), only on the innermost Y.
    x, w = Y, left(0)

    def layer(n, old):
        return attach(app(I, *([I] * (n-1)), KEY), old, P)

    for n in range(1, r+1):
        x, w = layer(n, x), layer(n, w)
    source = layer(r+1, x)
    diff = disjoint(source, w)
    assert len(diff) == 2*(r+1)
    assert round_at(source, diff) == w


def counter(n):
    g = bind("s", ("w", ("s", "s")))
    u = (g, g)
    for _ in range(n):
        u = ("w", u)
    return bind("z", app("z", I, bind("w", u)))


def no_right(n):
    # An independently bound counter, with no change to the right arm.
    # Check every whole-tree round and all the outside key copies.
    key = counter(0)
    d = decoder(0, key)
    b = bind("x", app("x", M, "x", d, I, ("x", "x")))
    terminal = b, b
    y = contract(contract(terminal, ""), "0000")
    assert not redexes(b)

    def wrap(t, ticks):
        for j in range(n):
            t = attach(counter(8*j+ticks), t, terminal)
        return t

    template = attach("key", "slot", terminal)
    [slot] = [r for r, u in positions(template) if u == "slot"]
    keys = [r for r, u in positions(template) if u == "key"]
    assert len(keys) == 2
    x = wrap(y, 0)
    current = x
    steps = list(path(y, b, d, terminal))
    assert len(steps) == 8
    for t, inner in enumerate(steps):
        marked = {slot*n+r for r in inner}
        for j in range(n):
            for r in keys:
                pos = slot*j+r
                term = at(current, pos)
                assert term == counter(8*(n-1-j)+t)
                [redex] = redexes(term)
                marked.add(pos+redex)
        current = round_at(current, marked)
    assert current == attach(counter(8*n), x, terminal)
    # The exact one-step fan stays in two states on each initial key.
    for i in range(8*n+1):
        assert one_round(counter(i)) == {counter(i), counter(i+1)}
    assert len({counter(i) for i in range(8*n+1)}) == 8*n+1


if __name__ == "__main__":
    assert not redexes(B)
    assert contract(contract(P, ""), "0000") == Y
    for i in (0, 1, 5):
        q = i+18
        assert left(q) == right(q)
        price = cost(2*q)
        threshold = i + 2*8 + q + 1
        assert price == threshold+1
        print("trial", i, "price", price, "budget", threshold)
    for r in (0, 1, 2, 5, 18):
        nested(r)
    print("nested fields", 5)
    for r in (0, 1, 3):
        no_right(r)
    print("unchanged right arm", [0, 1, 3])
