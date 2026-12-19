"""Recheck the two local grids and the cyclic playback separately.

Uses the actual local stage (a normal test decoder), and an independent
small recursive payload to test the playback. No search or trial decoder.
"""
from itertools import count
import json
from pathlib import Path
import runpy

base = Path(__file__).resolve().parents[1]
pr = runpy.run_path(str(base / "activation-order/replay.py"))
(at, plain, label, app, lam, need, I, K, omega, row, first, second,
 head, append, below, over, replay, one, linked, mask, reg, child, sites,
 fin, term, L) = (pr[k] for k in
    "at plain label app lam need I K omega row first second head "
    "append below over replay one linked mask reg child sites fin term L".split())
lift, stats = (pr["pr"][k] for k in ("lift", "stats"))
code = lam(2, app(0, 1, I))


def spine(t, i):
    return app(t, *([I]*i)) if i else t


def theta(c, i):
    return lam(1, spine(app(1, spine(0, c)), i))


def num(j):
    return lam(1, spine(0, j+1))


def succ(t):
    return lam(1, app(lift(t, 1), 0, I))


def raw(t):
    return app(t, I, code, t, K)


f = lam(5, app(4, 4, 3, 2, app(5, raw(2)),
               app(4, 4, 3, succ(2), 1, app(3, 4, 3, succ(2)), 0)))
g = lam(3, app(2, 2, 1, succ(0), app(3, raw(0)),
               app(1, 2, 1, succ(0)), app(1, 2, 1, 0)))
eta = lam(1, app(1, 0, I))
wrapper = (0, 1, 1)
down = (1, 0)
index = (0, 0, 1)
end_index = (1, 1)


def shape(c, i, closed, full):
    def stage(t, v, rest=None):
        a = int(not closed)
        h, k = lift(f, a), lift(g, a)
        end = app(k, h, k, t)
        return app(h, h, k, t, app(a, v), end if rest is None else rest(end))

    idx = (lambda j: num(c-1+j)) if closed else (lambda j: theta(c, j))
    if not full:
        return stage(idx(i), omega)
    p = app(spine(I if closed else app(0, I), i), code, idx(i), K)
    deep = stage(idx(i+1), omega)
    return stage(idx(i), p, lambda d: app(stage(idx(i+1), p), app(deep, d)))


def heads(t, path, where, times):
    for _ in range(times):
        t = append(t, path, head(t, where))
    return t


def pair_front(t, path, pos, c, i, closed):
    for _ in range(2):
        t = heads(t, path, pos, 5)
        for p in (index, end_index):
            t = append(t, path, pos+down+p+(0, 0))
    for offset in ((), down):
        t = heads(t, path, pos+offset+wrapper, 1)
    for offset in ((), down):
        guard = pos+offset+wrapper
        where = guard if closed else guard+(0,)*(3+i)+(1,)
        for _ in range(c):
            p = head(t, where)
            need(plain(at(t, p)) == term, "guard charge")
            t = append(t, path, p)
    need(len(path) == 16+2*c, "length of pi")
    return t


def local(c, i, closed):
    # Plug the deepest stage under the two applications. In the open case
    # push has an extra surrounding frame disjoint from the grid.
    r = lam(2, shape(c, i, False, False))
    pos = (0,)*(1 if closed else 2)
    start = lam(len(pos), app(r, 0 if closed else 1, I if closed else eta))
    x = label(start, count())
    pi, spec = [], []
    t = pair_front(x, pi, pos+(0, 0, 0, 0), c, i, False)
    need(plain(at(t, pos+(0, 0))) == lam(2, shape(c, i, False, True)),
         "open front pair")
    u = heads(x, spec, pos, 2)
    for p in (index, end_index):
        u = append(u, spec, pos+p+(0,)+(0,)*i)
    j = i+int(not closed)
    need(plain(u) == lam(len(pos), shape(c, j, closed, False)), "input")
    expected = []
    final = pair_front(u, expected, pos, c, j, closed)
    need(plain(final) == lam(len(pos), shape(c, j, closed, True)), "output")
    actual = over(x, pi, spec)
    need(actual == expected and replay(u, actual) == final, "wrong projection")
    need(replay(t, over(x, spec, pi)) == final, "reverse projection")
    return [c, i, closed, len(pi)]


def turn(c):
    # Here push(r) is <I,<I,I r>>, read(r) is I r. One opening
    # and the same 2c successive guard contractions give the pushed
    # endpoint after contracting its I r. No free variables in entries.
    guard = spine(I, c)
    d = lam(1, linked([guard, guard], app(0, 0)))
    r = app(d, d)
    edges = [()] + [offset+(0,)*i for offset in (first, second+first)
                    for i in reversed(range(c))]
    n = len(edges)
    path, masks = [r], [r]
    for i, p in enumerate(edges):
        if i:
            masks.append(lift(mask(path[-1], {p}), 1))
        path.append(one(path[-1], p))
    need(path[n] == linked([I, I], r), "example register shift")
    p0 = app(lam(2, linked(masks, 0)), term)
    need(one(p0, ()) == lam(1, linked(path[:-1], 0)), "mask substitution")

    read = app(I, app(1, I, K))
    push = linked([I, I], app(I, app(2, I, K)))
    rot = lam(1, app(2, row(push, 0), L))
    y = lam(3, row(app(omega, app(2, 2, 1, 0)),
                   row(read, row(read, app(2, 2, rot, 0)))))
    x = label(app(y, y, p0, fin), count())
    split = []
    t = heads(x, split, (), 3)
    for addr in sites:
        t = heads(t, split, addr+(1,), 5)
        t = append(t, split, addr)
    body = child+reg+(0,)
    t = append(t, split, body+(0, 0))
    t = append(t, split, body+(0, 1)+first+second*2+(1, 0, 0))
    t = heads(t, split, body, 4)
    sent = body+second*(n-1)+first+second*2
    t = heads(t, split, sent+(1,), 4)
    t = append(t, split, sent)
    b = [{reg+(1,)}, {reg}, {reg+(0,)+first}]
    need(len(split) == 26, "example controller length")
    need(plain(replay(x, b)) == plain(at(t, child)), "old child")

    def state(k):
        a, j = divmod(k, n)
        return linked([I, I]*a, path[j])

    # e_(k+1) extends e_k by the restriction of the preceding projected
    # block (initially b). Reuse the whole processed rectangle.
    src, z, block = x, t, b
    for k in range(2*n+1):
        projected = over(src, block, split)
        split = over(src, split, block)
        src, z = replay(src, block), replay(z, projected)
        need(replay(src, split) == z, "rectangle endpoints")
        entry = lam(1, linked([state(j+2+k) for j in range(n)], 0))
        need(plain(at(z, child)) == app(y, y, entry, fin), "wrong rotation")
        for addr in sites:
            need(plain(at(z, addr)) == state(k+1), "bad site")
            a, i = divmod(k, n)
            expected = [set(), set(), set()]
            expected[0 if i else 2] = {second*(2*a)+edges[i]}
            need([below(addr, rnd) for rnd in projected] == expected,
                 "projected order or position")
        block = [below(child, rnd) for rnd in projected]
    return [c, n, 2*n+1]


if __name__ == "__main__":
    print(json.dumps([local(c, i, d) for c, i in [(1, 0), (2, 1), (4, 3)]
                      for d in (False, True)]))
    print(json.dumps([turn(c) for c in (1, 2)]))
    print(json.dumps(stats, sort_keys=True))
