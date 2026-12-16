"""First-hit scores under one contraction. Python 3.12, no packages."""
from collections import Counter
from fractions import Fraction
from functools import cache
import json
from pathlib import Path
import runpy

p = runpy.run_path(str(Path(__file__).resolve().parents[1]
                      / "regular-separation/probe.py"))
app, one, need, redex = (p[k] for k in ("app", "one", "need", "redex"))
counts = Counter()


def bind(names, body):
    for name in reversed(names):
        body = (name, body, None)
    return body


@cache
def db(t, env=()):
    if isinstance(t, str):
        return env.index(t)
    if len(t) == 3:
        return (db(t[1], (t[0],)+env),)
    return tuple(db(x, env) for x in t)


def move(t, pos):
    counts["beta_steps"] += 1
    return one(t, pos)


def head(t, path=()):
    u = t
    for i in path:
        u = u[i]
    while not redex(u):
        need(len(u) == 2, "unexpected head display")
        path, u = path+(0,), u[0]
    return move(t, path)


def expose(t):
    for _ in range(90):
        if len(t) == 1:
            return t
        t = head(t)
    raise RuntimeError("inconclusive at head limit")


I = bind("i", "i")
O = bind("o", app("o", "o"))
omega = app(O, O)
zero = bind("bk", "k")
yes, no = bind("pq", "p"), bind("pq", "q")
toggle = bind("h", app("h", no, yes))
# One alternating row in the literal fixture, decoder n -> (I,n).
bits = bind("ej", app("j", toggle, yes))


def succ(n):
    return bind("bk", app("b", app(n, "b", "k")))


class Syntax:
    def __init__(self, f, g, delay):
        self.f, self.g = f, g
        d = bind("d", self.box(app("d", "d")))
        self.p = app(d, d)
        self.front = self.p
        for _ in range(delay):
            self.front = self.box(self.front)
        a = bind("dt", self.box(app("d", "d", "t")))
        self.s = app(a, a, omega)
        z = app("y", "y", "e", succ("j"), "t", I)
        self.y = bind("yejt", app(bits, "e", "j",
                                  bind("v", self.child("t", z)),
                                  bind("v", self.child(self.front, z))))

    def tail(self, n):
        return app(self.g, self.g, self.f, n, "a")

    def field(self, n, value, tail):
        return app(self.f, self.f, self.g, n, "a", app("a", value), tail)

    def box(self, x):
        return bind("a", self.field(zero, x, self.tail(zero)))

    def child(self, x, z):
        first = self.field(succ(zero), z, self.tail(succ(zero)))
        return bind("a", self.field(zero, x, app(first, self.tail(zero))))

    def state(self, j, t):
        return app(self.y, self.y, I, j, t, I)


def install(delay):
    u, w, n, a = "u", "w", "n", "a"
    s = Syntax(u, w, delay)
    f = bind("uwnazv", app(u, u, w, n, a, app(a, s.front),
                            app(u, u, w, succ(n), a, "z", s.tail(succ(n)), "v")))
    g = bind("wuna", app(s.field(succ(n), s.state(n, s.front),
                                  s.tail(succ(n))), s.tail(n)))
    return Syntax(f, g, delay)


def check_gate(delay):
    s = install(delay)
    a, b = s.front, s.state(zero, s.front)
    changed = s.box(a)
    # The one redex under each of the N top wrapper operands.
    pos = (0, 1) + (0, 0, 1, 1)*delay
    need(move(db(b), pos) == db(s.state(zero, changed)), "stored contraction")
    need(move(db(s.p), ()) == db(s.box(s.p)), "gate")
    need(expose(db(s.s)) == db(s.box(s.s)), "other anchor")
    l, r = db(s.box(b)), db(s.box(a))
    for _ in range(6):
        l = head(l, (0,))
    for _ in range(4):
        r = head(r, (0, 1))
    need(l == r == db(s.child(a, b)), "front/back link")
    counts["closed_links"] += 1
    j = zero
    for i in range(3):
        for t in (a, changed):
            actual = expose(db(s.state(j, t)))
            expected = s.child(t if i % 2 == 0 else a, s.state(succ(j), t))
            need(actual == db(expected), "wrong selected register")
            counts["branch_displays"] += 1
        j = succ(j)
    db.cache_clear()


def readings(bs, delay, offset):
    a, b = Counter(), Counter()
    for j, bit in enumerate(bs):
        for c, extra in ((a, 0), (b, bit)):
            c[j+delay+1+extra] += 1
            c[j+offset+1] -= 1
    diff = Counter(a)
    diff.subtract(b)
    for j in range(len(bs)+1):
        jump = (bs+[0])[j] - ([0]+bs)[j]
        need(diff[delay+1+j] == jump, "jump at wrong depth")
        counts["coefficients"] += 1
    for q in (Fraction(2, 3), Fraction(7, 8)):
        direct = sum(q**k*v for k, v in diff.items())
        rhs = q**(delay+1)*(1-q)*sum(q**j*v for j, v in enumerate(bs))
        need(direct == rhs, "finite polynomial")
        counts["rational_tests"] += 1


if __name__ == "__main__":
    for delay in (0, 1):
        check_gate(delay)
    for delay in (0, 1, 9):
        for offset in (0, 3):
            for start in (0, 4, 15, 48):
                for mod in (1, 2, 3):
                    readings([int(i >= start and i % mod == 0) for i in range(48)],
                             delay, offset)
    print(json.dumps(counts, indent=2, sort_keys=True))
