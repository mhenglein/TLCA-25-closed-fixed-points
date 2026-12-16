"""§90. A pair of signals must reach one operator.

The two alternatives have identical per-letter lower bounds from the
same binder to itself. Independently recalculate the rank requiring
both inputs at one place. Use ordinary beta only.
"""
from collections import Counter
from itertools import count, product

import signal_order as paths
from box_words import lift, plain, words
from check import ap, counts, i, lam, parse, spine, sub
from late_width import build, probe
from origin_cycles import at

stats = Counter()
eta = parse("λf z.f z")
zero = (0, 0, 0, 0)


def label(t):
    return zero, t if isinstance(t, int) else tuple(map(label, t))


def put(w, t):
    return tuple(map(max, w, t[0])), t[1]


def fill(t, v, n=0):
    w, u = t
    if isinstance(u, int):
        if u == n:
            return put(w, lift(v, n))
        return w, u-(u > n)
    return w, tuple(fill(c, v, n+lam(u)) for c in u)


def fire(t, path, log):
    a, u = t
    if path:
        return a, tuple(fire(c, path[1:], log) if j == path[0] else c
                        for j, c in enumerate(u))
    (h, (m,)), v = u
    q, j, x, y = h
    log.append(h)
    arg = put((0, q+1, j+1, 0), v)
    ans = put(a, put((1+min(x, y), 0, 0, j+1), fill(m, arg)))
    assert plain(ans) == sub(plain(m), plain(v))
    stats["checked steps"] += 1
    return ans


def enter(t, n, log):
    for _ in range(n):
        path = ()
        v = t[1]
        while not lam(v[0][1]):
            path += (0,)
            v = v[0][1]
        t = fire(t, path, log)
    return t


def split(t, bit, j, pending):
    # Expose the pair, complete the selected field and clear the two
    # or three applications in the recursive input. Wrapper stays intact.
    log = []
    pair = enter(t, 1, log)
    loc = (0, 1, 0) if bit else (0, 0, 1, 0)
    stage = enter(at(pair, loc), 3+(j != i), [])
    _, args = spine(plain(stage))
    assert len(args) == 5 and args[3] == ap(0, pending)
    child = at(stage, (0, 1, 1))
    return enter(child, 2+(j != i), log), log


def compare(copies, j, route):
    p, gate = build(copies)
    g, d = gate[0], p[0][1]
    v, pending = ap(g, j), ap(j, d, d, j)
    t = label(v)
    u = paths.label(v, count())
    src = at(u, (0,))[0][-1][0]
    for k, bit in enumerate(route, 1):
        t, log = split(t, bit, j, pending)
        pair = paths.enter(u, 1)
        loc = (0, 1, 0) if bit else (0, 0, 1, 0)
        stage = paths.enter(at(pair, loc), 3+(j != i))
        u = paths.enter(at(stage, (0, 1, 1)), 2+(j != i))
        assert plain(u) == plain(t) == v
        h = {s for a, s in at(u, (0,))[0] if a == src}
        for letters in product("AR", repeat=k):
            assert "".join("A"+b+"R" for b in letters) in h
            stats["coincident endpoints"] += 1
        peak = max(max(v) for v in words(t))
        if j == i:
            assert at(t, (0,))[0][0] == 3*k
            assert min(log[-1][2:]) == 3*k-1
            stats["joint"] += 1
        else:
            assert peak <= 3, (k, peak, log)
            assert at(t, (0,))[0][0] == 1
            assert log[-2][2] == 0 and log[-1][3] == 0
            assert log[-2][3] == log[-1][2] >= 2
            stats["separate"] += 1


if __name__ == "__main__":
    for m in (1, 2):
        probe(m)
        for mode in (i, eta):
            compare(m, mode, (0, 1, 1, 0, 0, 1))
    assert counts["standard and diagonal probes"] == 12
    assert paths.stats["checked steps"] == stats["checked steps"]
    print("PASS", stats, "with independent word replay and 12 probes")
