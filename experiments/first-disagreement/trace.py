"""The first different slot, with finite closed lambda terms. Python 3.12."""
from collections import Counter
from pathlib import Path
import json
import runpy

p = runpy.run_path(str(Path(__file__).resolve().parents[2]
                      / "experiments/gate-intervals/trace.py"))
one, need, app, I, lift, labelled, project, at, walk = (
    p[k] for k in ("one", "need", "app", "I", "lift", "labelled",
                   "project", "at", "walk"))
lam = p["e"]["lam"]
stats = Counter()


def geometry(n, m, terminal):
    # L(u,v) = lambda a b. b (a u) (a v)
    d = lam(4, app(0, app(1, app(3, 3, 2)), app(1, 2)))
    v = app(d, d, terminal)
    t, weights = v, {a: 0 for a, _ in walk(v)}
    left = (0, 0, 0, 1, 1)
    right = (0, 0, 1, 1)
    moves = []
    for j in range(n+m+1):
        for q in ((0,), ()):
            t, weights, step = labelled(t, weights, left*j+q)
            moves.append(step)
        need(at(t, left*(j+1)) == v, "wrong nested call")
    for i in range(m+1, n+1):
        need(weights[left*i] == 2, "unexpected label at binder")
        w = (0, 1)*i
        (path, a), _ = project(moves, left*i, w)
        (later, b), _ = project(moves[2*m:], left*i, w)
        need(path[:2] == (0, 1) and a[0] == i, "not absorbed")
        need(later[:5*m+2] == left*m+(0, 1) and b[:2*m+1] == (0, 1)*m+(i-m,),
             "wrong shift")
        stats["absorbed"] += 1
    need(at(t, left*n+right) == at(t, left*(n+m)+right) == terminal, "terminals")
    stats["interval_steps"] += len(moves)


def forest(f, g, x, child=None):
    f, g, x = lift(f, 1), lift(g, 1), lift(x, 1)
    end = app(g, g, f, 0)

    def stage(y, tail):
        return app(f, f, g, 0, app(0, y), tail)

    tail = end if child is None else app(stage(lift(child, 1), end), end)
    return (stage(x, tail),)


def gate(f, g):
    half = (forest(lift(f, 1), lift(g, 1), app(0, 0)),)
    return app(half, half)


def other(f, g):
    half = lam(2, forest(lift(f, 2), lift(g, 2), app(1, 1, 0)))
    return app(half, half, I)


def repeat(f, g, n):
    t = gate(f, g)
    for _ in range(n):
        t = forest(f, g, t)
    return t


def generators(n):
    # f = lambda r e a w v. ...,  g = lambda e r a. ...
    f = lam(5, app(4, 4, 3, 2, app(2, repeat(4, 3, n)),
                   app(4, 4, 3, 2, 1, app(3, 3, 4, 2), 0)))
    end = app(2, 2, 1, 0)
    g = lam(3, app(1, 1, 2, 0, app(0, other(1, 2)), end, end))
    return f, g


def trace(t, path):
    for q in path:
        t = one(t, q)
        stats["forest_steps"] += 1
    return t


def closed(t, k=0):
    if isinstance(t, int):
        return t < k
    return all(closed(c, k+(len(t) == 1)) for c in t)


def stored(u, n):
    k = u*n
    f, g = generators(k)
    gate0, s, aux = gate(f, g), other(f, g), repeat(f, g, k)
    front = (0, 0, 1, 1)
    child = (0, 1, 0, 0, 1, 1)
    need(closed(f) and closed(g) and closed(aux), "open generators")
    need(trace(gate0, [()]) == forest(f, g, gate0), "P")
    need(trace(s, [(0,), ()]) == forest(f, g, s), "S")
    launch = [(0,)+(0,)*i for i in reversed(range(5))]
    branch = [(0, 1)+(0,)*i for i in reversed(range(3))]
    common = forest(f, g, aux, s)
    need(trace(forest(f, g, s), launch) == common, "front")
    need(trace(forest(f, g, aux), branch) == common, "back")
    need(trace(gate0, [front*i for i in range(k)]) == aux, "N levels")

    r = (forest(f, g, gate0, app(0, 0)),)
    seq = [app(r, r)]
    for i in range(1, n+1):
        seq.append(forest(f, g, repeat(f, g, i*u), seq[-1]))
    seq.reverse()
    source = seq[0]
    need(closed(source), "open source")
    need(trace(source, [child*n]) == nest(f, g, seq, n, child, front),
         "bottom unfold")
    # Develop the old fronts simultaneously by depth within each batch.
    # Reverse order of the independent positions must yield the same term.
    for order in (range(1, n+1), range(n, 0, -1)):
        v = trace(source, [child*n])
        for j in range(u):
            for i in order:
                q = child*i+front*(1+(n-i)*u+j)
                need(at(v, q) == gate0, "wrong old terminal")
                v = trace(v, [q])
        need(v == forest(f, g, aux, source), "return")
        need(trace(forest(f, g, source), launch) == v, "fixedness")
    for i in range(n, 0, -1):
        v = trace(seq[i], [child*(n-i)])
        for j in range(u):
            for level in range(n-i+1):
                v = trace(v, [child*level+front*(1+(n-i-level)*u+j)])
        need(v == seq[i-1], "intermediate transfer")
        need(at(v, front) == repeat(f, g, (n-i+1)*u), "wrong exposed height")
        stats["intermediate"] += 1
    stats["stored_cases"] += 1
    stats["max_hidden_advance"] = max(stats["max_hidden_advance"], k)


def nest(f, g, seq, n, child, front):
    bottom = forest(f, g, gate(f, g), seq[-1])
    for i in reversed(range(n)):
        bottom = forest(f, g, at(seq[i], front), bottom)
    need(at(bottom, child*n+front) == gate(f, g), "initial selected gate")
    return bottom


if __name__ == "__main__":
    for m in (1, 2, 3):
        for n in (5, 11, 17):
            geometry(n, m, p["omega"])
    for u, n in ((2, 1), (2, 3), (3, 4)):
        stored(u, n)
    print(json.dumps(dict(stats), indent=2, sort_keys=True))
