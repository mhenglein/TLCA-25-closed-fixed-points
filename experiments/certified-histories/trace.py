"""Bounded literal controllers and shortest paths for certified histories."""
from collections import Counter
import json
from pathlib import Path
import runpy

prev = runpy.run_path(str(Path(__file__).resolve().parents[1] / "history-cycles/trace.py"))
(app, lam, lift, K, E, I, Q, h, pair, pushes, need, redex, at, head, normal) = (
    prev[k] for k in ("app", "lam", "lift", "K", "E", "I", "Q", "h", "pair",
                      "pushes", "need", "redex", "at", "head", "normal"))
stats = Counter()
Z0 = lam(3, pair(0, app(2, 2, 1, app(1, 0))))
zero = E


def succ(t):
    return lam(2, app(1, app(lift(t, 2), 1, 0)))


def gate(c):
    return lam(2, app(1, lift(c, 2), lift(c, 2), I, app(1, Q, 0)))


def default(c):
    v = lift(c, 2)
    return lam(2, app(v, v, I, app(1, 1, 0)))


def front(t, c, r, u, mode):
    # Test programs. Zero defaults, positives select a specified branch.
    # N at index m produces u*m operands. The even branch uses test data I.
    selector = lam(3, 2-mode)
    choose = app(t, lam(1, selector), lam(3, 2))
    n = lam(2, app(lift(t, 2), lam(1, app(0, *([2]*u))), 0))
    a = default(lift(c, 1))
    c = lift(c, 1)

    def reader(v):
        return lam(1, app(0, lift(n, 1), K, app(0, h, h, v), E))

    return app(choose, lam(1, app(0, a, a, I)), reader(lift(r, 1)),
               reader(app(0, Z0, Z0, app(c, c, I), I)), I)


def terminal(t, c):
    a = default(c)
    return app(t, I, I, a, a, I)


def kit(u, mode):
    # f,g,t,c,r,w,v under field a. Reconstruct the literal normal L.
    inner = app(6, 6, 5, succ(4), 3, 2, 1, app(5, 6, 5, succ(4), 3, 2))
    f = lam(7, app(6, 6, 5, 4, 3, 2, app(7, front(4, 3, 2, u, mode)),
                   app(inner, 0)))
    g = lam(5, app(4, 4, 3, succ(2), 1, 0, app(5, terminal(2, 1)),
                   app(3, 4, 3, succ(2), 1, 0), app(3, 4, 3, 2, 1, 0)))
    z = app(2, Z0, Z0, app(3, 3, I), app(2, Q, gate(3)))
    end = app(2, g, f, g, zero, 3, z)
    c = lam(4, app(2, f, f, g, zero, 3, z, app(0, 1), end))
    need(normal(c) and normal(gate(c)), "literal guards")
    return c


def advance(t, target, budget=300, forbidden=None):
    for i in range(budget):
        if t == target:
            stats["head_runs"] += 1
            return i
        need(forbidden is None or t != forbidden, "premature head stop")
        t = head(t, (), 1)
    raise AssertionError("head budget")


def trace(c, u, m):
    d = gate(c)
    p = app(Q, d)
    op = app(c, c, I)
    stream = app(Z0, Z0, op, p)
    t = zero
    for _ in range(m):
        t = succ(t)
    # Actual pre-installation checks.
    need(head(p, (), 4) == app(op, app(I, Q, d)), "gate exposure")
    need(head(head(p, (), 4), (1,), 1) == app(op, p), "old gate")
    a = default(c)
    s = app(a, a, I)
    need(head(s, (), 2) == app(op, s), "default exposure")
    advance(terminal(t, c), s, forbidden=p)
    advance(front(t, c, stream, u, 0), s, forbidden=p)
    if not m:
        return
    for r in (stream, app(I, Z0, Z0, op, app(I, Q, d))):
        for j in range(m+2):
            raw = front(t, c, pushes(p, u*j, r), u, 1)
            q = app(I, Q, d) if r != stream and m >= j else p
            for _ in range(max(0, u*(m-j))):
                q = app(op, q)
            advance(raw, q, forbidden=p)
            stats["shifted_reads"] += 1
    q = I
    for _ in range(u*m):
        q = app(op, q)
    advance(front(t, c, stream, u, 2), q, forbidden=p)
    stats["data_reads"] += 1


def finite_graph(k, u, limit):
    # Unweighted search on a truncated graph. The arithmetic lower bound
    # in the note deals separately with all untested addresses and repeats.
    # Extra data reads can start at P, the best possible terminal.
    todo = [("X", 0)]
    seen = set()
    depth = 0
    while todo:
        more = []
        for state in todo:
            if state == ("power", 0):
                return depth
            if state in seen:
                continue
            seen.add(state)
            kind, j = state
            if kind == "X" and j < limit:
                more.append(("X", j+1))
            if kind == "power":
                more.append(("power", j-1))
            more.append(("S", 0))
            for i in range(k, limit+1):
                more.append(("power", i*u))
                skipped = u*j if kind == "X" else 0
                more.append(("power", max(0, i*u-skipped)))
        todo = more
        depth += 1
    return None


if __name__ == "__main__":
    for u in (2, 3):
        for mode in (0, 1, 2):
            c = kit(u, mode)
            stats["normal_kits"] += 1
        for m in range(4):
            trace(K, u, m)  # keep the operator parameter small on long reads
    trace(kit(2, 1), 2, 1)
    for u in range(2, 7):
        for k in range(1, 17):
            need(finite_graph(k, u, k+3) == k+1, "shortest finite path")
            stats["finite_searches"] += 1
    stats["beta"] = prev["counts"]["beta"]
    print(json.dumps(stats, indent=2, sort_keys=True))
