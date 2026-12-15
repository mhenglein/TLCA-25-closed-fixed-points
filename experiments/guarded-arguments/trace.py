"""Finite checks for the guarded equations. Python 3.12. No search by fuel."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
p = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, omega = (p[k] for k in ("app", "lam", "I", "K", "omega"))
redex, walk, one, need = (p[k] for k in ("redex", "walk", "one", "need"))
lift = p["old"]["lift"]
selectors = [K, lam(2, 0)]


def pair(x, y):
    return (app(0, lift(x, 1), lift(y, 1)),)


def free(t, depth=0):
    if isinstance(t, int):
        return set() if t < depth else {t - depth}
    return set().union(*(free(c, depth + (len(t) == 1)) for c in t))


# Stages.lean, with all four list parameters I and index 0 for the outer a.
d = lam(2, app(0, app(1, 1, 0)))
Y = app(d, d)
aux_a = lam(5, app(4, 2, app(5, app(I, 2)),
                   app(4, app(I, 2), 1, app(3, app(I, 2)), 0)))
aux_b = lam(3, app(2, app(I, 0), app(3, app(I, app(I, 0))),
                   app(1, app(I, 0)), app(1, 0)))


def fix_f(a, g):
    return app(Y, (app(lift(a, 1), 0, lift(g, 1)),))


g0 = app(Y, (app(lift(aux_b, 1), fix_f(lift(aux_a, 1), 0), 0),))
f0 = fix_f(aux_a, g0)


def label(t):
    return (app(f0, I, app(0, lift(t, 1)), app(g0, I)),)


def rows(x, y):
    a, b = lift(x, 1), lift(y, 1)
    return [(label(pair(app(a, app(b, 0)), app(b, pair(0, a)))),),
            (label(I),)]


def half(bodies):
    # In each arm the current context is r, k, v.
    calls = [app(2, 2, sel, 0) for sel in selectors]
    m, n = bodies(*calls)
    return lam(2, app(0, (m,), (n,)))


def test():
    total = 0

    def run(t, *paths):
        nonlocal total
        for path in paths:
            t = one(t, path)
            total += 1
        return t

    def head(t, steps):
        for _ in range(steps):
            q, path = t, ()
            while not redex(q):
                need(isinstance(q, tuple) and len(q) == 2, "missing head")
                q, path = q[0], path + (0,)
            t = run(t, path)
        return t

    def full(t):
        paths = sorted((path for path, q in walk(t) if redex(q)),
                       key=len, reverse=True)
        return run(t, *paths)

    # Literal stage expansion with one free payload.
    raw, arg = 1, app(0, 1)
    start = app(f0, I, arg, app(g0, I))
    n = app(I, I)
    want = app(f0, I, app(0, n), app(f0, n, arg, app(g0, n), app(g0, I)))
    need(head(start, 8) == want, "first stage")
    need(label(0) == (start,) and free(label(I)) == set(), "classifier scope")

    # Unfold either branch to the literal abstraction before and after
    # supplying the state.
    v = half(rows)
    need(not free(v), "V closed")
    cases = 0
    for tag in (I, omega):
        calls = [app(v, v, sel, app(omega, tag)) for sel in selectors]
        targets = rows(*calls)
        for i in range(2):
            need(head(calls[i], 5) == targets[i], "tagged equation")
            need(head(app(calls[i], raw), 6) == run(app(targets[i], raw), ()),
                 "state consumption")
            cases += 1

    # F^2 loses the state even at arbitrary open values of x and y.
    x, y, state = 0, 1, 2
    a, b = rows(x, y)
    first, second = rows(a, b)
    body = run(app(first, state), ())
    need(free(body) == {x, y, state}, "missing initial state")
    payload = (0, 0, 1, 1, 0)
    out = run(body, payload + (0, 1, 1), payload + (1,))
    need(out == label(pair(app(a, label(I)), label(I))), "two-row erasure")
    need(free(out) == {x, y} and not free(second), "open iterate")

    # Develop the old call, the arm and tag redexes, and a copying step.
    def arms(m, n):
        return [app(I, pair(n, m)), app(I, n)]

    early = half(lambda m, n: (app(app(I, I), pair(n, m)), app(app(I, I), n)))
    w = full(early)
    need(w == half(arms), "new arm redexes")
    wp = full(w)
    need(wp == half(lambda m, n: (pair(n, m), n)), "arm development")
    tag = app(omega, app(I, I))
    # The two halves are distinct reducts, also distinct after development.
    need(w != wp, "provenance")
    after = [app(w, w, sel, app(omega, I)) for sel in selectors]
    dup = (pair(0, 0),)
    for i, sel in enumerate(selectors):
        q = full(app(dup, app(w, early, sel, tag)))
        for prefix in [(0, 0, 1), (0, 1)]:
            for local in [(0,), (0, 0), (0,), ()]:
                q = run(q, prefix + local)
        branch = pair(after[1], after[0]) if i == 0 else after[1]
        need(q == pair(branch, branch), "completed marked round")
    return dict(stage=1, tagged=cases, erased_rows=2, copied_branches=2,
                contractions=total)


if __name__ == "__main__":
    result = test()
    print(json.dumps(result, sort_keys=True))
    out = root / "results/guarded-arguments/trace.json"
    need(result == json.loads(out.read_text()), "stored result differs")
