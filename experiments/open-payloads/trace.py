"""Finite β replays for the applied list. No data-dependent search for equality."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
probe = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, need, one, walk, redex, I, K, omega = (
    probe[k] for k in ("app", "lam", "need", "one", "walk", "redex", "I", "K", "omega"))
lift = probe["old"]["lift"]
steps = 0


def at(t, p):
    for i in p:
        t = t[i]
    return t


def step(t, p):
    global steps
    steps += 1
    return one(t, p)


def head(t, n, at_path=(), arities=None):
    for _ in range(n):
        p = at_path
        a = at(t, p)
        while not redex(a):
            need(isinstance(a, tuple) and len(a) == 2, "stuck")
            p += (0,)
            a = a[0]
        if arities is not None:
            arities.append(len(p)-len(at_path)+1)
        t = step(t, p)
    return t


def succ(t):
    return lam(2, app(1, app(lift(t, 2), 1, 0)))


def printing(t, a, extended):
    # At any Church numeral the closed variant prints the positive payload
    # λr.r I. The extended version instead prints λr.r a.
    target = lam(1, app(0, I))
    if extended:
        return app(t, I, I, lam(2, app(0, 1)), a)
    return app(t, I, I, I, target)


def generators(u, extended=False):
    f, g, t, y, z = 4, 3, 2, 1, 0
    a = lift(u, 5)
    field = app(a, printing(t, a, extended))
    rec = app(f, f, g, succ(t), y, app(g, f, g, succ(t)))
    first = lam(5, app(f, f, g, t, field, app(rec, z)))
    f, g, t = 2, 1, 0
    a = lift(u, 3)
    field = app(a, printing(t, a, extended))
    second = lam(3, app(f, f, g, succ(t), field, app(g, f, g, succ(t)), app(g, f, g, t)))
    return first, second


zero = lam(2, 0)


def tail(f, g, i):
    return app(g, f, g, i)


def node(f, g, i, field):
    return app(f, f, g, i, field, tail(f, g, i))


def abstract(m, extended=False):
    f, g = generators(0, extended)
    return lam(1, node(f, g, zero, app(0, lift(m, 1))))


def variants(t, skip=None):
    yield t
    for p, a in walk(t):
        if redex(a) and p != skip:
            yield step(t, p)


def blocks(u, extended):
    f, g = generators(u, extended)
    k = zero
    lhs = node(f, g, k, app(u, K))
    counts = [0, 0]
    for v in variants(lhs, (0,)*4):
        seq = []
        l, r = v
        l, old = l
        l, index = l
        l, saved_g = l
        first, saved_f = l
        a = head(v, 5, arities=seq)
        need(seq == [5, 4, 3, 2, 1], "H arities")
        need(a[0][0] == app(saved_f, saved_f, saved_g, index), "H restart")
        need(a[1] == app(node(saved_f, saved_g, succ(index), old), r), "H tail")
        # Read the new field from the old first half, irrespective of edits.
        printed = at(first, (0,)*5+(0, 1))
        value = printed
        for arg in (I, I, index, saved_g, saved_f):
            value = probe["subst"](value, arg)
        need(a[0][1] == value, "H output")
        counts[0] += 1
    for v in variants(tail(f, g, k), (0, 0)):
        seq = []
        (left, saved_g), index = v
        first, saved_f = left
        a = head(v, 3, arities=seq)
        need(seq == [3, 2, 1], "G arities")
        need(a[1] == tail(saved_f, saved_g, index), "G restart")
        printed = at(first, (0,)*3+(0, 0, 1))
        value = printed
        for arg in (index, saved_g, saved_f):
            value = probe["subst"](value, arg)
        need(a[0] == node(saved_f, saved_g, succ(index), value), "G output")
        counts[1] += 1
    return counts


def reader():
    # z and a free. t chooses its fourth operand-independent result.
    f, _ = generators(1)
    test = app(f, lam(5, 1), I, lam(4, 4), I, I)
    need(head(head(test, 10), 4, (1,)) == app(1, 0), "open field")
    for u in (omega, app(omega, I)):
        h, _ = generators(u)
        need(sum(a == omega for _, a in walk(h)) == 1, "rigid site")
        need(all(v == h for v in variants(h)), "extra step")


def observer(n):
    u = lam(1, I)
    for _ in range(n):
        u = lam(1, app(0, u))
    return u


def endpoint(n, j, m):
    raw = m
    for _ in range(j):
        raw = abstract(raw)
    term = app(raw, observer(n))
    path = ()
    for l in range(j):
        term = head(term, 1, path)
        path += (0, 1)
        term = head(term, 1, path)
        if l == n:
            need(at(term, path) == I, "lost field")
            return term
    need(at(term, path) == app(m, observer(n-j)), "residual field")
    return term


def main():
    reader()
    stats = [blocks(u, ext) for ext in (False, True) for u in
             (I, lam(1, I), omega, app(omega, I), app(I, omega), 0)]
    limit = 6
    for n in range(limit+1):
        for j in range(n+2):
            left, right = (endpoint(n, j, m) for m in (0, 1))
            need((left == right) == (j == n+1), "syntax of displayed input")
    x = app(1, app(0, 2))
    for u, v, result in ((I, I, 0), (I, lam(1, I), I), (lam(1, I), I, I)):
        t = app(lam(2, x), u, v)
        need(head(t, 3 if u != I else 4) == result, "capture control")
    print(json.dumps(dict(max_n=limit, tries=stats, contractions=steps), sort_keys=True))


if __name__ == "__main__":
    main()
