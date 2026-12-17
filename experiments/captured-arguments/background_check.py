"""Finite beta controls on paths and a guarded transposition. Python 3.12."""
from collections import deque
from functools import lru_cache
import json

# Nameless syntax. Integers are bound indices and strings are free constants.
# A unary tuple is an abstraction and a binary tuple is application.
def islam(t):
    return isinstance(t, tuple) and len(t) == 1


def isapp(t):
    return isinstance(t, tuple) and len(t) == 2


def ap(t, *args):
    for a in args:
        t = (t, a)
    return t


def bind(t, x, d=0):
    if isinstance(t, str):
        return d if x == t else t
    if isinstance(t, int):
        return t
    if islam(t):
        return (bind(t[0], x, d+1),)
    return bind(t[0], x, d), bind(t[1], x, d)


def lam(names, t):
    for x in reversed(names.split()):
        t = (bind(t, x),)
    return t


def shift(t, n, d=0):
    if not n or isinstance(t, str):
        return t
    if isinstance(t, int):
        return t+n if t >= d else t
    if islam(t):
        return (shift(t[0], n, d+1),)
    return shift(t[0], n, d), shift(t[1], n, d)


def inst(t, arg, d=0):
    if isinstance(t, str):
        return t
    if isinstance(t, int):
        if t == d:
            return shift(arg, d)
        return t-1 if t > d else t
    if islam(t):
        return (inst(t[0], arg, d+1),)
    return inst(t[0], arg, d), inst(t[1], arg, d)


def head(t):
    spine = []
    while isapp(t):
        t, arg = t
        spine.append(arg)
    if not spine or not islam(t):
        return None
    return ap(inst(t[0], spine.pop()), *reversed(spine))


def reach(t, goal, n):
    for k in range(n+1):
        if t == goal:
            return k
        if k != n:
            t = head(t)
            assert t is not None
    raise AssertionError("requested finite head path not found")


@lru_cache(maxsize=16000)
def steps(t):
    if islam(t):
        return tuple((u,) for u in steps(t[0]))
    if not isapp(t):
        return ()
    l, r = t
    return (tuple((u, r) for u in steps(l)) +
            tuple((l, v) for v in steps(r)) +
            ((inst(l[0], r),) if islam(l) else ()))


def paths(t, x, p=""):
    if islam(t):
        return paths(t[0], x, p)
    if isapp(t):
        return paths(t[0], x, p+"L")+paths(t[1], x, p+"R")
    return [p] if t == x else []


def complete(t):
    if islam(t):
        return (complete(t[0]),)
    if not isapp(t):
        return t
    l, r = t
    if islam(l):
        return inst(complete(l[0]), complete(r))
    return complete(l), complete(r)


def counts(t):
    return 1 + sum(counts(i) for i in t) if isinstance(t, tuple) else 1


def walk(t, inspect, bound=None, cap=40000):
    work, seen, edges = deque([(t, 0)]), {t}, 0
    while work:
        s, d = work.popleft()
        inspect(s)
        if bound is not None and d >= bound:
            continue
        for r in steps(s):
            edges += 1
            if r not in seen:
                assert len(seen) < cap, "stopped without exhausting the graph"
                seen.add(r)
                work.append((r, d+1))
    return seen, edges


I = lam("i", "i")
DELTA = lam("x", ap("x", "x"))
OMEGA = ap(DELTA, DELTA)


def box(x):
    return lam("k", ap("k", x, I))


def swap(x, y):
    nxt = ap("g", "h", "d", "d", box("y"), box("x"))
    stage = lam("d a b", ap("b", lam("y h", ap("a", lam("x g", nxt)))))
    assert not steps(stage)
    return ap(stage, stage, box(x), box(y))


def orbit():
    initial = swap("X", "Y")
    moved = swap("Y", "X")
    lengths = [reach(initial, moved, 32), reach(moved, initial, 32)]
    words = set()
    def check(t):
        p, q = paths(t, "X"), paths(t, "Y")
        assert len(p) == len(q) == 1 and p[0] != q[0]
        words.add(p[0])
        assert head(t) is not None
    seen, e = walk(initial, check)
    assert moved in seen
    leaves = sorted(w for w in words if not any(v != w and v.startswith(w) for v in words))
    assert len(leaves) >= 2
    assert all(any(v.startswith(w) for v in leaves) for w in words)
    return dict(terms=len(seen), contractions=e, head_steps=lengths,
                addresses=sorted(words), prefix_maximal=leaves, maximum_size=max(map(counts, seen)))


def righttest():
    d = lam("s n z", ap("s", "s", "n", ap("s", "s", "n", "z")))
    base = ap(d, d, ap(lam("t", OMEGA), I))
    def check(t):
        p = paths(t, "X")
        assert len(p) == 1 and p[0] and set(p[0]) == {"R"}
    t = ap(base, "X")
    assert reach(t, ap(base, t), 3) == 3
    seen, e = walk(t, check, bound=8)
    return dict(bound=8, terms=len(seen), contractions=e,
                lengths=sorted({len(paths(u, "X")[0]) for u in seen}))


if __name__ == "__main__":
    assert head(ap(lam("x y", "x"), "y")) == ("y",)
    assert inst((1,), 0) == (1,)
    assert head(ap(lam("x", lam("y", ap("x", "y"))), 0)) == ((1, 0),)
    assert head(OMEGA) == OMEGA and complete(OMEGA) == OMEGA
    print(json.dumps(dict(guarded=orbit(), right=righttest()), indent=2, sort_keys=True))
