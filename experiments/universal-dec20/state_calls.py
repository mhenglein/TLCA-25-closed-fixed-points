"""Finite controls for sections 80 through 85.

A Krivine machine records original sites consulted at the first two calls.
Only the three tests below are run. No state classifier is implemented.
An exhausted fuel limit raises UNKNOWN. Single contractions in the smaller
witnesses are also checked with an independent named-substitution engine.
"""
from collections import Counter
from itertools import product

from cuts import I, O, app, lam, redexes
from frames import C, J, K, head, normal, normalize, stage, stats, t0
from replay import at, nodes, shift

D = lam(5, app(3, J, I, I, I,
               app(3, J, C, K, I, 4, 2, 1, app(4, 4, 3, 2, 1), 0)))
PREFIX = app("S", "I", "I", "I", app("K", "I", "I"))
Y_SITE = "0"*5 + "11"
counts = Counter()


def field(e, p, q, x):
    return (app(0, shift(e, 1), shift(p, 1), shift(q, 1),
                stage(shift(p, 1), shift(q, 1), 0, t0, shift(x, 1))),)


def bracket(t):
    if isinstance(t, tuple):
        return app("S", bracket(t[0]), bracket(t[1]))
    if isinstance(t, int):
        return "I" if t == 0 else ("K", t-1)
    return "K", t


def compile_tree(t):
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return bracket(compile_tree(t[0]))
    return compile_tree(t[0]), compile_tree(t[1])


def code(r):
    def tree(t):
        if isinstance(t, tuple):
            return app(3, tree(t[0]), tree(t[1]))
        return {"S": 2, "K": 1, "I": 0}[t]

    return lam(4, tree((PREFIX, r)))


def small_calls():
    c = code("I")
    assert normal(c) and normal(D)
    a, b = app(c, J, I, I, I), app(c, J, C, K, I)
    assert normalize(a, 200) == normalize(b, 200) == I
    for p, q, y in product([I, K], [J, C], [I, K, O, (D, D)]):
        h = app(D, D, c, p, q)
        t = (h, y)
        seen = head(t, 5)
        exact = (a, app(b, D, p, q, h, y))
        assert seen == exact
        # Contract the next D D under c,p,q,y, or just after their supply.
        early = head(t, 1)
        j, = [pos for pos in redexes(early) if at(early, pos) == (D, D)
              and pos[:4] == (0,)*4]
        k, = [pos for pos in redexes(exact) if at(exact, pos) == (D, D)
              and pos[:2] == (1, 0)]
        assert head(head(early, 1, j), 4) == head(exact, 1, k)
        counts["early"] += 1
        # Direct check of the decoded layer with a non-strict last argument.
        update = lam(2, (0, 1))
        program = lam(5, field(4, 3, 2, (1, (update, 0))))
        out = head(app(program, D, p, q, h, y), 5)
        assert out == field(D, p, q, (h, (update, y)))
        assert out != field(D, p, q, (h, y))
        counts["labels"] += 1


def leaf(x):
    return (x, (), "")


class Calls:
    """Keep input site names under substitution, including under binders."""

    def __init__(self):
        self.touched = set()
        self.fuel = 2_000_000

    def wh(self, c, args=(), intercept=False):
        args = list(reversed(args))
        while True:
            self.fuel -= 1
            if self.fuel < 0:
                raise RuntimeError("UNKNOWN: weak head step cap")
            t, env, pos = c
            if pos:
                self.touched.add(pos)
            if isinstance(t, int):
                if t < 0:
                    return t, args[::-1]
                c = env[t]
            elif len(t) == 2:
                args.append((t[1], env, pos+"1"))
                c = (t[0], env, pos+"0")
            else:
                if intercept and pos == "b":
                    assert len(args) == 5
                    return "call", args[::-1]
                if not args:
                    return "binder", c
                c = (t[0], (args.pop(),)+env, pos+"0")

    def reify(self, c, depth=0):
        h, args = self.wh(c)
        if h == "binder":
            (body,), env, pos = args
            return (self.reify((body, (leaf(-100-depth),)+env, pos+"0"), depth+1),)
        if h <= -100:
            h = depth+99+h
            assert h >= 0
        return app(h, *(self.reify(a, depth) for a in args))

    def layer(self, t, args=()):
        r = leaf(-3)
        h, a = self.wh(t, (*args, r))
        assert h == -3 and len(a) == 4
        assert [self.reify(z) for z in a[:3]] == [D, -1, -2]
        h, a = self.wh(a[-1])
        assert h == -1 and len(a) == 6
        h, a = self.wh(a[-2])
        assert h == -3 and len(a) == 1
        return a[0]


def inspect(update, expected, lost):
    term = lam(5, field(4, 3, 2, (1, (update, 0))))
    q = code(compile_tree(term))
    assert normal(q)
    dp = set("".join(map(str, p)) for p in nodes(D))
    qp = set("".join(map(str, p)) for p in nodes(q))
    assert at(D, tuple(map(int, Y_SITE))) == 0
    a, b = (D, (), "a"), (D, (), "b")
    machine = Calls()
    call = machine.layer(a, [b, (q, (), "q"), leaf(-1), leaf(-2), leaf(-4)])
    h, args = machine.wh(call, intercept=True)
    assert h == "call"
    machine.layer(call)
    assert {"q"+p for p in qp} <= machine.touched
    assert {"b"+p for p in dp} <= machine.touched
    assert {"a"+p for p in dp} - machine.touched == {"a"+Y_SITE}
    assert machine.reify(args[-1]) == expected
    assert (("a"+Y_SITE) not in machine.touched) == lost
    counts["read_sites"] += len(qp)+2*len(dp)-int(lost)
    counts["steps"] += 2_000_000-machine.fuel
    counts["dropped"] += int(lost)


if __name__ == "__main__":
    small_calls()
    inspect(I, -4, False)
    inspect(lam(2, (0, 1)), ((0, -4),), False)
    inspect((I,), I, True)
    print(dict(sorted(counts.items())), dict(stats))
