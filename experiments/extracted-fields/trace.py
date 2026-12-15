"""Closed and open beta checks for recovered fields. Python 3.12."""
import json
from pathlib import Path
import runpy
from itertools import islice

root = Path(__file__).resolve().parents[2]
model = runpy.run_path(str(root / "experiments/long-arguments/trace.py"))
app, lam, I, K, O, one, redex, walk, need, D = (
    model[k] for k in ("app", "lam", "I", "K", "O", "one", "redex", "walk", "need", "D"))
K2 = lam(2, 0)
T = app(4, 4, 3, 2, 1, 1)
V = lam(5, app(3, 3, T, app(2, I, T)))


def box(a, b):
    return app(D, D, a, b)


def generator(code, tag):
    return app(V, V, D, code, tag, tag)


def head(t):
    path, u = (), t
    while not redex(u):
        need(isinstance(u, tuple) and len(u) == 2, "head stopped")
        path += (0,)
        u = u[0]
    return one(t, path)


def fields(t):
    q = t[1]
    u = t[0]
    depth = 0
    while len(u) == 1:
        need(len(u[0]) == 2, "body of pending binder")
        u = u[0][0]
        depth += 1
    return u[1], q, depth


def paths(t):
    return [p for p, r in walk(t) if redex(r)]


def reducts(t, bound):
    seen = active = {t}
    edges = 0
    for _ in range(bound):
        nxt = set()
        for a in active:
            for p in paths(a):
                nxt.add(one(a, p))
                edges += 1
        active = nxt - seen
        seen = seen | active
    return seen, edges


def positions():
    # Open variables 0 and 1 stay free. Crossing a pending binder shifts 0.
    skeletons, edges = reducts(box(0, 1), 10)
    depths = set()
    for t in skeletons:
        p, q, depth = fields(t)
        need(p == depth and q == 1, "open positions")
        depths.add(depth)
    total = 0
    for x, y in ((app(I, K), O), (box(K2, I), app(I, O)), (app(O, I), box(O, K))):
        terms, n = reducts(box(x, y), 6)
        left, _ = reducts(x, 6)
        right, _ = reducts(y, 6)
        for t in terms:
            p, q, _ = fields(t)
            need(p in left and q in right, "closed field changed")
        edges += n
        total += len(terms)
    return dict(skeletons=len(skeletons), depths=sorted(depths),
                filled_terms=total, checked_edges=edges)


def phases():
    need(not paths(V), "V is not normal")
    pending = exposed = 0
    for code in ((I,), (K,), (K2,)):
        for tag in (I, K, K2):
            start = generator(code, tag)
            need(paths(start) == [(0, 0, 0, 0)], "unprotected call")
            t = start
            for _ in range(5):
                need(t[1] == tag, "pending tag")
                pending += 1
                t = head(t)
            need(t == box(start, app(code, I, start)), "restart")
            for _ in range(4):
                t = head(t)
                need(fields(t)[:2] == (start, app(code, I, start)), "side field")
                exposed += 1
            for j in range(1, 6):
                u = start
                for _ in range(j):
                    u = box(u, app(code, I, start))
                for _ in range(j):
                    u = fields(u)[0]
                need(u == start, "first field chain")
    return dict(pending=pending, exposed=exposed)


def timing():
    ends = []
    for delay in (0, 1, 4, 16, 64, 256):
        fn = (app(O, I),)
        for _ in range(delay):
            fn = app(I, fn)
        term = app(fn, K)
        events = list(islice(model["cost"]["machine"](term), 3*delay+120))
        table = model["cost"]["interval_table"](events)
        outer = [entry for i, entry in table.items() if events[i][1] == 0]
        need(len(outer) == 1 and outer[0][2] == 3*delay+2, "isolated call")
        ends.append(outer[0][2])
        for _ in range(delay+1):
            term = head(term)
        need(term == app(O, I), "constant answer")
    return {"isolated_lengths": ends}


def four():
    calls = 0
    for s in (I, K, O, box(K, I)):
        earlier = None
        for x, y in ((O, s), (app(O, I), s), (s, O), (s, app(O, I))):
            # M(x,y) = (lambda u.C(u,y)) (x y). The four rows are
            # given by one program before and after extracting x y.
            answer = app(x, y)
            program = app((box(0, y),), answer)
            need(one(program, ()) == box(answer, y), "table equation")
            events, spines, table = model["replay"](program, 420)
            if earlier is not None:
                need(earlier == events, "different exterior run")
            earlier = events
            pairs = [(spines[i][1], size) for i, (_, _, size) in sorted(table.items())
                     if events[i][1] == 1]
            need(len(pairs) > 15, "short column")
            for j, (value, size) in enumerate(pairs):
                need(value == answer and size == j+4, "first field")
                calls += 1
    return {"recovered_calls": calls}


def tests():
    return {**positions(), **phases(), **timing(), **four()}


if __name__ == "__main__":
    out = root / "results/extracted-fields/trace.json"
    result = tests()
    print(json.dumps(result, sort_keys=True))
    need(result == json.loads(out.read_text()), "stored result differs")
