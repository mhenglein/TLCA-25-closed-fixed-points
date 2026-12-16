"""Two reversals, a cubic operator and changes of representation in pure beta."""
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
p = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, head, one, need = (p[k] for k in ("app", "lam", "head", "one", "need"))
steps, ident, omega = (p["old"][k] for k in ("steps", "I", "omega"))
d = lam(3, app(1, app(2, 2, 1, app(1, 0))))
half = lam(1, app(d, d, app(0, 0)))
f = app(half, half)
w = lam(2, app(f, app(1, 1, 0)))


def rev(g, x):
    return app(d, d, g, x)


def tail(g, j, x):
    y = rev(g, x)
    for _ in range(j):
        y = app(g, y)
    return rev(g, y)


def equations():
    g, x = 0, 1
    r = rev(g, x)
    need(head(r, 3) == app(g, rev(g, app(g, x))), "reversal")
    need(head(tail(g, 0, app(g, x)), 3) ==
         app(g, rev(g, head(r, 3))), "commutation")
    need(head(f, 1) == app(d, d, f), "self-reference")
    cube = app(f, app(f, app(f, x)))
    need(head(app(f, x), 4) == one(cube, (1, 0)), "open cubic law")
    need(head(app(w, w, x), 2) == app(f, app(w, w, x)), "fixed family")
    for j in range(17):
        need(head(tail(g, j, x), 3) == app(g, tail(g, j + 1, x)), "tail")
        y = app(f, x)
        for _ in range(j):
            y = app(f, y)
        expanded = one(app(f, y), (0,))
        need(one(expanded, (1,) * (j + 1) + (0,)) == tail(f, j, x), "at F")
    return 5 + 2 * 17


def slot(m, j):
    return lam(m, m - 1 - j)


def rotate(m):
    ys = [app(1, slot(m, j)) for j in range(1, m)]
    return lam(2, app(0, *ys, app(f, app(1, slot(m, 0)))))


def tagged(h, a):
    r = lam(1, app(0, a, 0))
    k = lam(1, app(0, r))
    g = lam(2, app(0, lam(1, app(h, app(2, k)))))
    return r, k, g


def right(t):
    path = []
    while not isinstance(t, int):
        if len(t) == 1:
            path.append(t)
        t = t[-1]
    return (t - len(path), None) if t >= len(path) else (None, path[-1-t])


def first_binder(t):
    while isinstance(t, tuple) and len(t) == 2:
        t = t[1]
    return t


def emissions():
    total = 0
    for m in range(2, 8):
        g = rotate(m)
        for i in range(m):
            for j in range(3):
                t = app(tail(g, j, 0), slot(m, i))
                for _ in range(5 + m):
                    need(first_binder(t) in [slot(m, l) for l in range(m)], "rotation stop")
                    t = head(t, 1)
                    total += 1
                u = app(tail(g, j + 1, 0), slot(m, (i + 1) % m))
                need(t == (app(f, u) if i == m - 1 else u), "rotated successor")
    return total


def inspect_all(term, n, check):
    seen, level = set(), {term}
    edges = 0
    for i in range(n + 1):
        nxt = set()
        for t in level:
            need(check(t), "path invariant")
            if i < n:
                for pos, target in steps(t):
                    need(one(t, pos) == target, "step")
                    nxt.add(target)
                    edges += 1
        seen.update(level)
        level = nxt - seen
    return [len(seen), edges]


def probes():
    counts = []
    for h in (f, lam(1, app(0, 0)), omega):
        for a in (ident, app(omega, omega)):
            r, k, g = tagged(h, a)
            need(head(app(g, 0, k), 4) == app(h, app(0, k)), "projection")
            q = app(tail(g, 0, omega), k)
            more = app(h, app(tail(g, 1, omega), k))
            need(head(q, 7) == more, "complete output")
            for start in (q, head(q, 5), more):
                counts.append(inspect_all(start, 2, lambda u: right(u) == (None, r)))
    return [sum(col) for col in zip(*counts)]


def check_all():
    return dict(equations=equations(), rotation_stops=emissions(),
                open=inspect_all(app(f, 0), 6, lambda t: right(t) == (0, None)),
                probes=probes())


if __name__ == "__main__":
    result = check_all()
    need(result == json.loads((root / "results/tail-substitution/trace.json").read_text()), "fixture")
    print("PASS", result)
