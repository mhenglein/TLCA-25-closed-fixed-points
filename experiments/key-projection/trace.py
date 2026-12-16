"""Project actual steps over splits and compare binder origins."""
from collections import Counter
from itertools import count
import json
from pathlib import Path
import runpy

old = runpy.run_path(str(Path(__file__).resolve().parents[1] / "stored-keys/trace.py"))
at, plain, label, step, walk, app, lam, need, redex, I, K, omega, lift = (
    old[k] for k in ("at", "plain", "label", "step", "walk", "app", "lam",
                     "need", "redex", "I", "K", "omega", "lift"))
data, e, frame, succ, trunk, printed, tail, register = (
    old[k] for k in ("data", "e", "frame", "succ", "trunk", "printed",
                     "tail", "register"))
stats = Counter()


def variables(t, depth=0, path=()):
    if isinstance(t, int):
        if t == depth:
            yield path
    else:
        for i, u in enumerate(t):
            yield from variables(u, depth+(len(t) == 1), path+(i,))


def after(body, p, q):
    if p == q:
        return
    if q[:len(p)] != p:
        yield q
        return
    rest = q[len(p):]
    if rest[0] == 1:
        for v in variables(body):
            yield p+v+rest[1:]
    else:
        need(rest[:2] == (0, 0), "binder is not a redex")
        yield p+rest[2:]


def develop(t, selected, other=()):
    left, right = set(selected), set(other)
    while left:
        p = max(left, key=lambda a: (len(a), a))
        left.remove(p)
        body = plain(at(t, p+(0, 0)))
        right = {r for q in right for r in after(body, p, q)}
        t = step(t, p)
        stats["contractions"] += 1
    return t, right


def head(t, p=()):
    v = plain(at(t, p))
    while not redex(v):
        v, p = v[0], p+(0,)
    return p


def append(t, path, p):
    path.append({p})
    return develop(t, {p})[0]


def over(t, path, across):
    # One square per pair of parallel rounds including empty projections.
    result = []
    for chosen in path:
        arg, row, rest = t, chosen, []
        for other in across:
            a, down = develop(arg, row, other)
            b, across_row = develop(arg, other, row)
            need(develop(a, down)[0] == develop(b, across_row)[0],
                 "different labelled endpoints")
            stats["squares"] += 1
            arg, row = b, across_row
            rest.append(down)
        t, across = develop(t, chosen)[0], rest
        result.append(row)
    return result


def below(p, chosen):
    return {q[len(p):] for q in chosen if q[:len(p)] == p}


def binders(t):
    return {p: at(t, p)[0][-1] for p, u in walk(plain(t))
            if isinstance(u, tuple) and len(u) == 1}


def read(t, chosen):
    return {at(t, q+(0,))[0][-1] for q in chosen}


def follow(s, edges):
    return {y for x, y in edges if x in s}


def replay(t, path):
    for chosen in path:
        t = develop(t, chosen)[0]
    return t


first = (0, 0, 1)
second = (0, 1)


def row(l, v):
    return lam(1, app(0, lift(l, 1), lift(v, 1)))


def tracking(mode, n):
    grow = mode == "grow"
    if grow:
        param = lam(2, register(0))
        key = lam(1, app(1, 0, K))
        arg = lam(2, trunk(0, printed(0), app(2, 1, succ(0), tail(0))))
    else:
        param, key, arg = data(0), 0 if mode == "store" else I, e
    half = lam(2, row(key, app(1, 1, arg)))
    x = label(app(half, half, param), count())
    split, right = [], []
    t = x
    for _ in range(2):
        t = append(t, split, head(t))
    if grow:
        for _ in range(2):
            t = append(t, split, head(t, first+(0,)))
    hole = second+(1, 0, 0, 1, 0) if grow else second+(1, 0, 0, 1, 1)
    for _ in range(2):
        t = append(t, split, head(t, hole))
    u = x
    for _ in range(5 if grow else 6):
        if grow:
            q = head(u, (1, 0, 0))
        else:
            sites = [p for p, v in walk(plain(u)) if redex(v) and p[:1] == (1,)]
            need(len(sites) == 1, "deterministic turn")
            q = sites[0]
        u = append(u, right, q)
    need(plain(u) == plain(at(t, second)), "common child")
    ao, bo = binders(at(t, second)), binders(u)
    need(ao.keys() == bo.keys(), "matching binders")
    edges = {(ao[p], bo[p]) for p in ao}
    danger = set(binders(at(t, first)).values())
    sources = []
    z = x
    for chosen in right:
        sources.append(read(z, chosen))
        z = develop(z, chosen)[0]
    path = []
    total = 0
    for i in range(1, n+1):
        path = right+[below(second, c) for c in over(x, path, split)]
        trace, ok = x, sources
        for idx, chosen in enumerate(path):
            if idx and idx % len(right) == 0:
                ok = [follow(s, edges) for s in ok]
            need(read(trace, chosen) <= ok[idx % len(right)], "origin")
            stats["occurrences"] += len(chosen)
            trace = develop(trace, chosen)[0]
        proj = over(x, path, split)
        end = replay(at(t, first), [below(first, p) for p in proj])
        expected = (lam(1, old["probe"]["old"]["subst"](register(i), K))
                    if grow else data(i) if mode == "store" else I)
        need(plain(end) == expected, "wrong key")
        total += sum(len(below(first, p)) for p in proj)
    reachable = set.union(*sources)
    for _ in range(len(binders(x))):
        reachable = follow(reachable, edges)
    hits = bool(danger & reachable)
    need(hits == (mode != "skip"), "cycle check on control")
    stats[mode+"_key_steps"] = total
    stats[mode+"_levels"] = n


def spine(i):
    return lam(1, app(0, *([I]*(i+1))))


def check_open(limit):
    code, subst = old["code"], old["probe"]["old"]["subst"]
    t = 0
    for i in range(limit+1):
        closed = spine(i)
        ready = label(app(closed, I, code, closed, K), count())
        ready = develop(ready, {head(ready)})[0]
        for j in range(i+1):
            p = head(ready)
            need(p == (0,)*(3+i-j) and plain(at(ready, p)) == app(I, I),
                 "guard arity")
            ready = develop(ready, {p})[0]
            stats["required"] += 1
        need(plain(ready) == app(I, code, closed, K), "release")
        start = app(t, I, code, t, K)
        waiting = [start]
        seen = set()
        while waiting:
            raw = waiting.pop()
            if raw in seen:
                continue
            seen.add(raw)
            use = subst(raw, spine(0))
            paths = [p for p, v in walk(raw) if redex(v)]
            if not paths:
                need(raw == app(0, I, *([I]*i), code,
                                lam(1, app(1, 0, *([I]*i))) if i else 0, K),
                     "blocked")
            for p in paths:
                a = step(label(raw, count()), p)
                b = label(use, count())
                op = plain(at(b, p+(0,)))
                while any(redex(v) for _, v in walk(op)):
                    q = next(q for q, v in walk(op) if redex(v))
                    op = plain(develop(label(op, count()), {q})[0])
                need(op in [spine(k) for k in range(i+1)], "numeral operator")
                need(subst(plain(a), spine(0)) == plain(step(b, p)), "lift")
                stats["contractions"] += 2
                stats["open_edges"] += 1
                waiting.append(plain(a))
        stats["open_states"] += len(seen)
        t = lam(1, app(lift(t, 1), 0, I))
if __name__ == "__main__":
    check_open(3)
    tracking("skip", 4)
    tracking("store", 4)
    tracking("grow", 2)
    print(json.dumps(stats, sort_keys=True))
