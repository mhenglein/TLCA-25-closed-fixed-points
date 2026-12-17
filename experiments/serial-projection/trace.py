"""Literal register, stamped (219) histories and residual squares on its controller."""
from itertools import count
import json
from pathlib import Path
import runpy

pr = runpy.run_path(str(Path(__file__).resolve().parents[1] / "key-projection/trace.py"))
(at, plain, label, step, walk, app, lam, need, redex, I, K, omega, lift, row,
 first, second, head, append, below, over, spine, replay) = (
    pr[k] for k in ("at", "plain", "label", "step", "walk", "app", "lam",
                    "need", "redex", "I", "K", "omega", "lift", "row",
                    "first", "second", "head", "append", "below", "over",
                    "spine", "replay"))
T = lam(1, I)


def succ(t):
    return lam(1, app(lift(t, 1), 0, I))


half = lam(2, row(0, app(1, 1, succ(0))))
initial = app(half, half, T)


def data(n):
    d = initial
    for _ in range(n):
        d = row(T, d)
    return d


def stamp(t, pos, tag):
    word, kids = t
    if not pos:
        return (tag,) + word, kids
    j = pos[0]
    return word, kids[:j] + (stamp(kids[j], pos[1:], tag),) + kids[j+1:]


def signs(word, tag):
    out = set()
    for item in word:
        if isinstance(item, tuple):
            sign, child = item
            if child[0] == tag:
                out.add(sign)
            out.update(signs(child, tag))
    return out


def event(t, p, tag, prev=None):
    if prev is not None:
        need(signs(at(t, p+(0,))[0], prev) == {"R", "A"}, "broken transmission")
    return step(stamp(t, p+(0,), tag), p)


def paths(t, tag=-1, prev=None, paid=0):
    # All individual orders on the small tests. No merging of unlabelled states.
    sites = [(p, v) for p, v in walk(plain(t)) if redex(v)]
    if not sites:
        yield plain(t), paid
    for p, v in sites:
        charge = v == app(I, I)
        u = event(t, p, tag, prev if charge else None)
        yield from paths(u, tag-1, tag if charge else prev, paid+charge)


def last_field(limit):
    values = []
    raw = T
    for j in range(limit+1):
        runs = list(paths(label(raw, count())))
        need(runs and all(v == T and n == j for v, n in runs), "last field")
        values.append(len(runs))
        raw = succ(raw)
    return values


def project(n):
    # Replace surrounding list contexts by passive pairs. Keep two sites
    # under the controller, the real zero application and the exact update.
    key = app(omega, 0)
    controller = lam(2, row(row(key, key), app(1, 1, row(T, 0))))
    x = label(app(controller, controller, initial), count())
    a, b = [], []
    top = append(x, a, head(x))
    top = append(top, a, head(top))
    u = append(x, b, head(x, (1,)))
    u = append(u, b, head(u, (1,)))
    for _ in range(2):
        p = (1,) + second + (1, 0)
        u = append(u, b, head(u, p))
    need(plain(u) == plain(at(top, second)), "different child")
    schedule = []
    for _ in range(n):
        schedule = b + [below(second, c) for c in over(x, schedule, a)]
    proj = over(x, schedule, a)
    final = replay(top, proj)
    need(plain(at(final, second+(1,))) == data(n+1), "terminal")
    for branch in (first, second):
        addr = first + branch + (1,)
        t = at(top, addr)
        marks = []
        for tag, group in enumerate(proj, 1):
            positions = below(addr, group)
            need(len(positions) == 1, "one copy per stored site")
            p, = positions
            guard = plain(at(t, p)) == app(I, I)
            t = event(t, p, -tag, marks[-1] if marks and guard else None)
            if guard:
                marks.append(-tag)
        need(plain(t) == data(n) == plain(at(final, addr)), "stored endpoint")
        need(len(marks) == n, "chain length")
    return {"turns": n, "linked_per_site": len(marks), "sites": 2,
            "residual_squares": pr["stats"]["squares"]}


def release(k):
    # Normal code on a free index. After release there are choices of
    # reduction order, including inside the operand of K.
    code = lam(2, app(0, app(1, I, I), I))
    t = label(app(spine(k), I, code, spine(k), K), count())
    prev = None
    for i in range(k+2):
        p = head(t)
        need(sum(bool(redex(v)) for _, v in walk(plain(t))) == 1, "spine")
        if i:
            need(plain(at(t, p)) == app(I, I), "guard")
        t = event(t, p, -i-1, prev)
        prev = -i-1 if i else None
    need(plain(t) == app(I, code, spine(k), K), "wrong release")
    pending, edges, ends = [t], 0, 0
    while pending:
        t = pending.pop()
        ps = [p for p, v in walk(plain(t)) if redex(v)]
        if not ps:
            need(plain(t) == I, "decoder")
            ends += 1
        for p in ps:
            edges += 1
            pending.append(event(t, p, -k-2-edges, prev))
    return [k, edges, ends]


if __name__ == "__main__":
    print(json.dumps({"projection": project(7), "successor_orders": last_field(5),
                      "release_index_edges_orders": [release(i) for i in range(5)]},
                     sort_keys=True, indent=2))
