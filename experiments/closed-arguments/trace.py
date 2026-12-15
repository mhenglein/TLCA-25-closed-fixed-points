"""Finite controls for a hidden argument. Indexed and fresh-name β-replay."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
lib = runpy.run_path(str(root / "experiments/contractive-tails/trace.py"))
app, lam, I, K, O, one, redex, walk, need, lift, constructors, expand = (
    lib[k] for k in ("app", "lam", "I", "K", "O", "one", "redex", "walk", "need",
                     "lift", "constructors", "expand"))
forest, tail = constructors()


def pair(x, y):
    return (app(0, lift(x, 1), lift(y, 1)),)


def box(x):
    return (forest(0, lift(x, 1)),)


def chain(x):
    return (app(O, box(pair(0, lift(pair(x, box(x)), 1)))),)


def head(t):
    p, s = (), t
    while not redex(s):
        need(isinstance(s, tuple) and len(s) == 2, "head block stalled")
        p, s = p + (0,), s[0]
    return one(t, p)


def generator():
    def protect(t, depth):
        if isinstance(t, int):
            need(t < depth, "open code")
            return t
        if len(t) == 1:
            return (protect(t[0], depth + 1),)
        l, r = (protect(a, depth) for a in t)
        return app(depth, l, r) if redex(t) else app(l, r)
    v = lam(2, app(0, I, 1, 0))
    q = (protect(lam(3, chain(app(2, 2, 1, 0))), 0),)
    need(not any(redex(r) for t in (v, q) for _, r in walk(t)), "normal halves")
    return v, q


def clear(term, target):
    # Locate reinserted identities by differences from the literal target.
    def find(a, b, p):
        if a == b:
            return None
        if isinstance(a, tuple) and len(a) == 2 and a[0] == I and a[1] == b:
            return p
        need(isinstance(a, tuple) and isinstance(b, tuple) and len(a) == len(b),
             "unexpected change in target")
        for i, (s, t) in enumerate(zip(a, b)):
            where = find(s, t, p+(i,))
            if where is not None:
                return where
        raise AssertionError("missing difference")
    n = 0
    while term != target:
        term = one(term, find(term, target, ()))
        n += 1
    return n


def inspect(t):
    # Open the first binder and locate its occurrence by binding depth.
    b = t[0]
    def visit(s, d, path):
        if isinstance(s, int):
            if s == d:
                yield path
        else:
            for i, u in enumerate(s):
                yield from visit(u, d + (len(s) == 1), path+(i,))
    path, = visit(b, 0, ())
    need(path[-3:] == (0, 0, 1), "pair position")
    u = b
    for i in path[:-3]:
        u = u[i]
    need(u[0][0][0] == 0 and u[0][1][0][0][0] == 0, "pair heads")
    return u[0][1][0][0][1]


def calls():
    v, q = generator()
    steps, probes = [], 0
    for tag in (I, K, O, app(O, K), box(I)):
        src = app(v, v, q, tag)
        x = src
        for _ in range(6):
            need(len(x) == 2 and x[1] == tag, "pending argument")
            if tag in (I, O):
                for p, t in walk(x):
                    if not redex(t):
                        continue
                    y = one(x, p)
                    if len(y) == 2:
                        need(y[1] == tag, "pending step after prefix")
                    else:
                        need(inspect(y) == src, "completed head")
                    probes += 1
            x = head(x)
        need(len(x) == 1 and inspect(x) == src, "lost successor")
        steps.append(clear(x, chain(src)))
        need(inspect(chain(src)) == src, "lost marker in normal forest")
    return steps, probes

def links():
    # The two closed pairs are endpoints of one link. Use constant
    # normal endpoint programs in this control, with no self-reference.
    count = moved = 0
    for t, x, y in ((I, I, K), (K, K, I), (lam(2, 0), K, I)):
        a, b = pair(t, x), pair(t, y)
        f = lam(5, app(4, 4, 3, 2, app(5, a),
                       app(4, 4, 3, lib["succ"](2), 1, app(3, 4, 3, lib["succ"](2)), 0)))
        g = lam(3, app(2, 2, 1, lib["succ"](0), app(3, b),
                       app(1, 2, 1, lib["succ"](0)), app(1, 2, 1, 0)))
        j = lib["numeral"](0)
        t0 = app(g, f, g, j)
        def body(value, rest):
            return app(f, f, g, j, app(0, value), rest)
        left = body(a, expand(t0, 0, 3))
        right = expand(body(b, t0), 0, 5)
        need(left == right, "closed link")
        count += 1
        for z in (1, app(1, K)):
            payload = pair(z, x)
            m = body(payload, t0)
            for n in [expand(m, 0, 5), body(payload, expand(t0, 0, 3))]:
                need(sum(u == app(0, payload) for _, u in walk(n)) == 1, "open label")
                moved += 1
    return count, moved


def tests():
    steps, probes = calls()
    count, moved = links()
    return {"inserted_identities": steps, "pending_steps": probes,
            "finite_links": count, "open_payload_trials": moved}


if __name__ == "__main__":
    result = tests()
    recorded = json.loads((root / "results/closed-arguments/trace.json").read_text())
    need(recorded == result, "changed trace")
    print("PASS", result)
