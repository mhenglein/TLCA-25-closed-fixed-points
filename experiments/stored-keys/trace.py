"""Serial prices, open indices and a recurring universally specializable step."""
from collections import Counter
from itertools import count
import json
from pathlib import Path
import runpy

lab = runpy.run_path(str(Path(__file__).resolve().parents[1] / "labelled-cut/trace.py"))
at, plain, label, step, probe = (
    lab[k] for k in ("at", "plain", "label", "step", "probe"))
walk, app, lam, need, redex, I, K, omega = (
    probe[k] for k in ("walk", "app", "lam", "need", "redex", "I", "K", "omega"))
stats = Counter()


def succ(t):
    return lam(2, app(0, probe["old"]["lift"](t, 2)))


def numeral(k):
    t = K
    for _ in range(k):
        t = succ(t)
    return t


# Test decoding the original index itself.
code = lam(2, app(0, 1, I))
zero = lam(3, app(0, I, code, 1))
more = lam(4, app(0, I, 3, zero, 2, 2, 1, I))


def printed(t):
    return app(t, zero, more, more, t, I, K)


def one(t, p):
    stats["steps"] += 1
    return step(t, p)


def wh(t, p=()):
    v = plain(at(t, p))
    while not redex(v):
        v, p = v[0], p+(0,)
    return one(t, p)


def sites(t):
    return [p for p, v in walk(t) if redex(v)]


def counts(limit):
    need(not sites(printed(0)), "guard at a free index")
    for k in range(limit+1):
        index = numeral(k)
        t = label(printed(index), count())
        guards = 0
        for _ in range(12*(k+2)):
            x = plain(t)
            need(x[1] == K, "final operand")
            rs = sites(x)
            need(len(rs) == 1 and not any(rs[0]), "unique spine")
            if plain(at(t, rs[0])) == app(I, I):
                guards += 1
            t = one(t, rs[0])
            if guards == k+1:
                break
        else:
            raise AssertionError("insufficient fuel")
        need(plain(t) == app(I, code, index, K), "release")
        for _ in range(5):
            t = wh(t)
        need(plain(t) == index, "wrong original argument")
        stats["guards"] += guards
    stats["count_steps"] = stats["steps"]


lift = probe["old"]["lift"]
f = lam(5, app(4, 4, 3, 2, app(5, printed(2)),
               app(4, 4, 3, succ(2), 1, app(3, 4, 3, succ(2)), 0)))
g = lam(3, app(2, 2, 1, succ(0), app(3, printed(0)),
               app(1, 2, 1, succ(0)), app(1, 2, 1, 0)))
ff, gg = lift(f, 1), lift(g, 1)


def tail(t):
    return app(gg, ff, gg, t)


def trunk(t, w, rest):
    return app(ff, ff, gg, t, app(1, w), rest)


def register(n, t=0):
    if n == 0:
        return trunk(t, omega, tail(t))
    return trunk(t, printed(t), app(register(n-1, succ(t)), tail(t)))


def growth(limit):
    need(not sites(f) and not sites(g), "normal generators")
    start = stats["steps"]
    for n in range(limit):
        r = lam(2, register(n))
        top = (0, 0)+(1, 0)*n
        z = label(r, count())
        old = at(z, top+(0, 1, 1))[0][0]
        for _ in range(5):
            z = wh(z, top)
        target = lam(2, register(n+1))
        need(plain(z) == target, "shift")
        need(old in lab["depth"](at(z, top+(1, 0, 0, 1, 1))[0]), "old omega")
        pushed = lam(2, trunk(0, printed(0), app(r, 1, succ(0), tail(0))))
        path = (0, 0, 1, 0)
        z = wh(wh(label(pushed, count()), path), path)
        need(plain(z) == target, "push")
        stats["registers"] += 1
    stats["register_steps"] = stats["steps"]-start


def w(x):
    return lam(1, app(0, lift(x, 1), I))


def half(a):
    return lam(1, app(a+1, 0, app(0, w(0))))


def other(a, b):
    return lam(1, app(b+1, 0, app(0, lam(2, app(0, half(a+3), 1)))))


def frame(v):
    return app(1, other(1, 0), app(0, w(other(1, 0)), v))


def data(j):
    v = app(half(1), other(1, 0))
    for _ in range(j):
        v = frame(v)
    return lam(2, v)


def pair(v):
    return lam(1, app(0, I, lift(v, 1)))


e = lam(2, frame(app(2, 1, 0)))
r = lam(2, pair(app(1, 1, e)))
o = app(r, r)


def canonical(n, j):
    u = app(o, data(j))
    for _ in range(n):
        u = pair(u)
    return u


def special():
    need(not sites(r), "normal controller")
    start = stats["steps"]
    v = label(app(half(1), other(1, 0)), count())
    for _ in range(6):
        ps = sites(plain(v))
        need(len(ps) == 1, "single active data site")
        v = one(v, ps[0])
    need(plain(v) == frame(app(half(1), other(1, 0))), "turn")
    args = [I, K, lam(2, 0), lam(3, app(2, 0, app(1, 0)))]
    for x in args:
        for y in args:
            # Abstract the actual two open components over f,g.
            def install(v):
                t = label(app(lam(2, v), lam(2, lift(x[0], 1)),
                              lam(2, lift(y[0], 1))), count())
                t = one(one(t, (0,)), ())
                return plain(one(one(t, (0, 0)), (0,)))
            need(install(half(1)) == x and install(other(1, 0)) == y,
                 "simultaneous specialization")
            stats["specializations"] += 1
    stats["data_steps"] = stats["steps"]-start


def begins(v):
    # Recognize H at its application. Names are bare de Bruijn indices.
    if isinstance(v, int) or len(v) != 2 or not redex(v):
        return False
    body = v[0][0]
    if isinstance(body, int) or len(body) != 2:
        return False
    op = body[0]
    if isinstance(op, int) or len(op) != 2 or not isinstance(op[0], int):
        return False
    return op[0] >= 1 and v[0] == half(op[0]-1)


def complete(t, offset, lookup):
    t = label(t, count())
    for _ in range(64):
        for p, u in walk(plain(t)):
            if redex(u) and u != o and not begins(u):
                t = one(t, p)
                break
        else:
            n, j = lookup[plain(t)]
            need(j-n == offset, "unexpected offset after completion")
            stats["completions"] += 1
            return
    raise AssertionError("completion fuel")


def actual():
    start = stats["steps"]
    # R' = lambda r h c. < h c, r r h e(c) > .
    real = lam(4, app(0, app(2, 1), app(3, 3, 2, lift(e, 1))))
    need(not sites(real), "consumer controller normal")
    tests = [(I, K), (lam(2, 0), I), (K, I), (I, I)]
    stream = I
    for x, y in reversed(tests):
        stream = lam(1, app(0, app(1, lam(2, lift(x[0], 1)),
                                   lam(2, lift(y[0], 1))), lift(stream, 1)))
    consumer = lam(1, stream)
    for j in range(4):
        t = label(app(real, real, consumer, data(j)), count())
        hole = (0, 0)+(1, 1)*j
        old = at(t, (1,)+hole)[0][0]
        for _ in range(3):
            t = wh(t)
        prefix = (0, 0, 1)
        t = wh(t, prefix)
        for x, y in tests:
            field = prefix+(0, 0, 1)
            t = wh(wh(t, field), field)
            loc = field+(1, 1)*j
            need(old in lab["depth"](at(t, loc)[0]), "lost old redex")
            for side in (0, 1):
                p = loc+(side, 0)
                t = one(one(t, p+(0,)), p)
            need(plain(at(t, loc)) == app(x, y), "actual guard")
            prefix += (0, 1)
            stats["residuals"] += 1
    stats["actual_steps"] = stats["steps"]-start


def prefixes(limit):
    start = stats["steps"]
    lookup = {canonical(n, j): (n, j)
              for n in range(limit+2) for j in range(2*limit+3)}
    current = {(canonical(0, 0), 0)}
    seen = set()
    for level in range(limit+1):
        nxt = set()
        for t, offset in current:
            complete(t, offset, lookup)
            seen.add((t, offset))
            if level < limit:
                z = label(t, count())
                for p in sites(t):
                    b = begins(plain(at(z, p)))
                    u = plain(one(z, p))
                    if u in lookup:
                        n, j = lookup[u]
                        need(j-n == offset+b, "canonical turn count")
                        stats["canonical_edges"] += 1
                    stats["edges"] += 1
                    stats["new_turns"] += b
                    nxt.add((u, offset+b))
        current = nxt-seen
    stats["prefix_steps"] = stats["steps"]-start
    stats["max_prefix"] = limit


if __name__ == "__main__":
    counts(16)
    growth(6)
    special()
    actual()
    prefixes(7)
    print(json.dumps(stats, sort_keys=True))
