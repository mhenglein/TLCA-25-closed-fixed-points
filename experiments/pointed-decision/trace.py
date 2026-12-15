"""Replay the application graph and measure the two sides of each push."""
from itertools import islice
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
old = runpy.run_path(str(root / "experiments/divergent-cost/trace.py"))
app, lam, I, O, need, machine, one, walk = (
    old[k] for k in ("app", "lam", "I", "O", "need", "machine", "one", "walk"))
D = (app(0, 0),)
E = (app(0, 0, app(0, 0)),)


def lookup(t, p):
    for i in p:
        t = t[i]
    return t


def sites(t):
    return {p for p, v in walk(t) if isinstance(v, tuple) and len(v) == 2}


def ancestry(x, steps):
    origin = {p: p for p in sites(x)}
    fired = set()
    for p in steps:
        fired.add(origin[p])
        body = lookup(x, p+(0, 0))
        # Every free occurrence of the top bound variable gets an operand.
        copies = []
        for q, v in walk(body):
            if isinstance(v, int):
                u, depth = body, 0
                for i in q:
                    depth += len(u) == 1
                    u = u[i]
                if depth == v:
                    copies.append(q)
        new = {}
        for pos, mark in origin.items():
            rel = pos[len(p):]
            if pos[:len(p)] != p:
                new[pos] = mark
            elif rel[:2] == (0, 0):
                new[p+rel[2:]] = mark
            elif rel[:1] == (1,):
                for dst in copies:
                    new[p+dst+rel[1:]] = mark
        x = one(x, p)
        need(set(new) == sites(x), "ancestry domain")
        origin = new
    return x, origin, fired


def graph(x, left, right):
    r, back, _ = ancestry(x, left)
    v, forward, stop = ancestry(x, right)
    need(r == app(v, v), "not a join")
    edges = {p: set() for p in sites(x)}
    for p, src in forward.items():
        edges[src].add(back[(0,)+p])
    start = back[()]
    todo = [start]
    reach = {start}
    while todo:
        for q in edges[todo.pop()]:
            if q not in reach:
                reach.add(q)
                todo.append(q)
    live = set(reach)
    while True:
        rest = {s for s in live if edges[s] & live}
        if rest == live:
            break
        live = rest
    return len(reach), bool(stop & reach), bool(live)


def driver(m, tag, h=None):
    slow = 0
    for _ in range(m):
        slow = app(2, slow)
    # d,u,w have indices 2,1,0. h, when present, is free above all three.
    l, r = app(2, 2, (slow,), 0), app(1, app(2, 2, I, 0))
    c = lam(3, app(l, r) if h is None else app(3, l, r))
    return app(c, c, I, app(O, tag))


def proof(m, h=None):
    # Reduce three setup binders, then only the state and the identity.
    return [(0, 0), (0,), ()] + [
        ((0,) if h is None else (0, 1))+(0, 1, 0)] * m + [(1,)]


def checks():
    zero = app((app((app(1, 1),), app(0, I)),), E)
    normal = app((app(0, app(0, I)),), D)
    left = [(), (), (0,), (1,)]
    good = [(), ()]
    dead = [(), (1,), (1, 0), (1,), ()]
    g = graph(zero, good + [()], dead)
    need(g == (1, True, True), "discarded copy")
    need(graph(normal, left, left + [(0,), (1,)]) == g, "opposite answers")
    need(ancestry(normal, left + [(0,), (1,), ()])[0] == I, "identity control")
    need(graph(zero, good + [()], good) == (1, False, True), "earlier discard")
    need(graph(app(I, I, app(I, I)), [], [(0,), ()]) == (1, True, False),
         "simple identity control")
    total = 0
    for m in range(2, 14):
        for tag in (I, O, app(D, I), app(E, E), zero):
            x = driver(m, tag)
            need(graph(x, proof(m), [])[1:] == (False, True), "zero certificate")
            z = driver(m, tag, True)
            need(ancestry(z, proof(m, True))[0] == app(0, z, z), "open bridge")
            total += 1
    return dict(twin_graphs=2, zero_graphs=total, open_bridges=total)


def pushes(t, env=()):
    # Keep the actual operand closures so descent charges every alias lookup.
    stack = []
    while True:
        if isinstance(t, int):
            yield "var", len(stack), None
            t, env = env[t]
        elif len(t) == 2:
            arg = (t[1], env)
            yield "push", len(stack), arg
            stack.append(arg)
            t = t[0]
        else:
            need(stack, "unexpected display")
            yield "pop", len(stack), None
            env = (stack.pop(),) + env
            t = t[0]


def segment(t, env, count, cap):
    # In the literal programs the first unmatched pushes on the left
    # spine persist by the proof. The sample itself cannot decide that.
    active = []
    done = {}
    seen = 0
    for i, (kind, h, arg) in enumerate(islice(pushes(t, env), cap)):
        need(h == len(active), "stack")
        if kind == "push":
            active.append((i, arg))
        if kind == "pop":
            j, _ = active.pop()
            done[j] = i-j+1
        if len(active) >= count+4:
            seen = i+1
            break
    need(seen, "UNKNOWN at visit cap")
    return active[:count], done, seen


def times():
    measured = clocks = control = 0
    ends = []
    p = (app(D, app(0, 0)),)
    for m, stages in ((2, 14), (3, 10), (4, 8), (5, 7), (0, 28)):
        start = driver(m, O) if m else app(p, p)
        left, done, n = segment(start, (), stages+1, 3000)
        measured += n
        s = 3
        for j, (i, arg) in enumerate(left[:-1]):
            L = left[j+1][0] - i
            right, _, n = segment(*arg, 1, 150000)
            R = right[0][0]+1
            measured += n
            if m:
                need(L == j+8 and done[i+1] == j+7, "setup")
                need(R == 1+s+L, "operand")
                s = 3 + m*(1+s)
                clocks += 1
            else:
                need(L == R, "symmetric calls")
                control += 1
        ends.append([m, j, L, R])
    return dict(operand_pairs=clocks, symmetric_controls=control,
                times_m_j_left_right=ends, machine_visits=measured)


def tests():
    return {**checks(), **times()}


if __name__ == "__main__":
    result = tests()
    print(json.dumps(result, sort_keys=True))
    need(result == json.loads((root / "results/pointed-decision/trace.json").read_text()),
         "recorded results differ")
