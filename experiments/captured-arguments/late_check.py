"""Closed codes with a delayed first live zero. Pure de Bruijn beta paths."""
from collections import Counter
import json

from background_check import (I, OMEGA, ap, complete, counts, head, inst,
                              isapp, islam, lam, paths, steps)
from origins_check import driver
from primitive_check import parts
from retained_check import forest
from sites_check import free, insert

ZERO = lam("s z", "z")
YES = lam("p b", ap("p", I))
NO = lam("p b", "b")
G = lam("x", ap(OMEGA, "x"))


def succ(t):
    return lam("step end", ap("step", t))


def num(n):
    t = ZERO
    for _ in range(n):
        t = succ(t)
    return t


def guard(t, i):
    if islam(t):
        return (guard(t[0], i),)
    if isapp(t):
        return ap(i, guard(t[0], i), guard(t[1], i))
    return t


def encoded(t):
    assert not free(t)
    q = lam("g", guard(t, "g"))
    assert not steps(q)
    return q


Q = encoded(G)
CALL = ap(Q, I)


def controller(never=False):
    # q (lambda x.I) I is the identity at either Scott constructor.
    g = ap("q", lam("x", I), I)
    again = ap("l", "l", "r", "n")
    step = ap("n", lam("n", again), YES)
    branch = guard(again if never else step, g)
    l = lam("l q n", ap("q", lam("r", branch), NO))
    assert not free(l) and not steps(l)
    return l


def move_root(t, n):
    for _ in range(n):
        t = head(t)
        assert t is not None
    return t


def test(q, left, never=False):
    l = controller(never)
    state = ZERO if never else num(left-1)
    return move_root(ap(l, l, q, state), 3)


def chain(q, m, n, a, never=False):
    for j in reversed(range(n)):
        a = ap(test(q, m-j, never), Q, a)
    return a


def delayed(a, m, n, never=False):
    t = "q"
    for _ in range(n):
        t = succ(t)
    return lam("q", chain("q", m, n, ap(a, t), never))


def closed(m, end):
    return lam("q", chain("q", m, m, end))


def operator(m, never):
    return lam("x a", ap("a", ZERO, ap("x", delayed("a", m, 1, never))))


def outer(n, t):
    for i in reversed(range(n)):
        t = ap("a", num(i), t)
    return lam("a", t)


def one(t, freeze):
    if not isinstance(t, tuple) or t == OMEGA or (freeze and t == CALL):
        return None
    if isapp(t) and islam(t[0]):
        return inst(t[0][0], t[1])
    for j, part in enumerate(t):
        u = one(part, freeze)
        if u is not None:
            return (*t[:j], u, *t[j+1:])
    return None


def path(t, goal, freeze=False, cap=8000):
    for i in range(cap+1):
        if t == goal:
            return i
        t = one(t, freeze)
        assert t is not None, ("wrong finite endpoint", counts(goal))
    raise AssertionError("no certification in step budget")


def sequence(m, never=False):
    n = operator(m, never)
    assert not free(n) and not steps(n)
    assert len(paths(inst(n[0], "z"), "z")) == 1
    t = "z"
    row = []
    for j in range(m):
        q = "q"
        p = test(q, m-j, never)
        assert not steps(p)
        path(insert(p, {"q": ZERO}), NO)
        endpoint = test(q, m-j-1, never) if never or j+1 < m else YES
        path(insert(p, {"q": succ(q)}), endpoint)
        t = ap(n, t)
        expected = outer(j+1, ap("z", delayed("a", m, j+1, never)))
        row.append(path(t, expected))
        assert not steps(expected) and len(paths(expected, "z")) == 1
    if never:
        return row
    c = closed(m, CALL)
    assert not free(c) and len(steps(c)) == 1
    cutoff = outer(m+1, ap("z", c))
    first = path(ap(n, t), cutoff, True)
    assert len(steps(cutoff)) == 1
    shown = outer(m+1, ap("z", closed(m, G)))
    assert complete(complete(cutoff)) == shown
    live = 2
    assert sum(u == OMEGA for _, u in parts(shown)) == 1
    assert all(u == shown for u in steps(shown))
    # Delta of the raw row can advance Q I. Recreate the old Q I,
    # literally, by advancing D on the changed C.
    r = driver(0, "v", lam("i", n))
    x = ap(r, c)
    assert len(paths(x, "v")) == 1 and len(steps(x)) == 2
    cp = complete(c)
    assert cp != c and complete(x) == ap(complete(r), cp)
    target = ap(ap(cp, ZERO), ap(r, delayed(cp, m, 1)))
    reached = move_root(complete(x), 7)
    assert reached == target
    def finish_inside(parent):
        l, (body, y) = parent
        a = path(l, complete(CALL))
        b = path(y, c, True)
        return ap(complete(complete(CALL)), ap(body, c)), a, b
    # Install G on the left and C in the right field by congruence.
    final, reveal, fresh = finish_inside(reached)
    assert final == ap(G, x)
    return dict(m=m, operator_size=counts(n), prefix=row, cutoff=first, reveal_rounds=live,
                finish_after_development=7+reveal+fresh+1, fresh_suffix=fresh)


def repeated_observer():
    c = Counter()
    for m in (1, 2, 3):
        for n in range(1, m+1):
            a = delayed("s", m, n)
            assert len(paths(a, "s")) == 1
            v = ap("z", a)
            for _ in range(n):
                v = ap(OMEGA, forest(v))
            for _ in range(4):
                assert len(paths(v, "s")) == 1
                c["prefix_stages"] += 1
                v = complete(v)
        f = lam("X s", ap(OMEGA, forest(ap("X", delayed("s", m, 1)))))
        code = encoded(f)
        norm = lam("x a", ap("a", I, ap("x", code)))
        assert not steps(norm) and not free(norm)
        assert len(paths(inst(norm[0], "x"), "x")) == 1
        c["normal_wrappers"] += 1
    return c


if __name__ == "__main__":
    print(json.dumps({"positive_time": [sequence(m) for m in range(1, 5)],
                      "endless_prefix": sequence(6, True),
                      "local_state": repeated_observer()}, indent=2, sort_keys=True))
