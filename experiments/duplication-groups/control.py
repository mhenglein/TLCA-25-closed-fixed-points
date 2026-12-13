"""Finite checks of the supply in §3. Only explicit beta paths count."""
from collections import Counter
from pathlib import Path
import json
import runpy


e001 = runpy.run_path(str(Path(__file__).resolve().parents[1] / "fixed-descent/control.py"))
app, lam, check = (e001[k] for k in ("app", "lam", "check"))
I, K, S, L = e001["I"], e001["K"], e001["S"], lam(2, 0)
LIMIT = 512


def bind(names, body):
    for x in reversed(names.split()):
        body = (x, body, None)
    return body


def indices(t, env=()):
    if isinstance(t, str):
        return env.index(t)
    if len(t) == 3:
        return (indices(t[1], (t[0],) + env),)
    if len(t) == 2:
        return tuple(indices(c, env) for c in t)
    # Closed combinator inserted before translation.
    return t


def supply(tree):
    """Construct M(p,q) and Q. The names used for K and Y are all distinct."""
    leaves = str(tree)
    r = leaves.count("S") + 1
    s = leaves.count("K") + r
    n = max(1, r, s + 1)
    ys = [f"y{i+1}" for i in range(n)]
    es = [f"e{i+1}" for i in range(n)]

    def fill(t):
        if t == "K":
            return es.pop(0)
        if t == "S":
            return app(ys.pop(0), es.pop(0))
        return tuple(fill(c) for c in t)

    term = fill(tree)
    payload = app(ys.pop(0), app(es.pop(0), I), I, I, I)
    final = app("t", app("a", "c1", app("b", "c2")), app(term, payload))
    erase = es.pop(0)
    w = app(erase, final, app(f"p{n}", f"q{n}", *es, *ys))
    for j in range(n, 1, -1):
        w = app(f"p{j-1}", f"q{j-1}", bind(f"p{j} q{j} e{j} y{j}", w))
    entry = app("left", bind("p1 c1", app("right", bind("q1 c2", w))))
    m = bind("t a b c", app("p", bind("j", app("j", "q", "c")),
                              bind("left right e1 y1", entry)))
    body = app("h", bind("p i", app("h", bind("q j", app("k", "i", "j", K, m)))))
    q = bind("x u k", app(bind("h", body), bind("l", app("l", "x", "u"))))
    return n, indices(q), indices(bind("p q", m))


def order_three(q):
    """Add one parameter per application and abstraction, including inside Q."""
    params = []

    def code(t, env=()):
        if isinstance(t, int):
            return env[t]
        a = f"v{len(params)}"
        params.append(a)
        if len(t) == 2:
            return app(a, code(t[0], env), code(t[1], env))
        x = f"x{len(env)}"
        return app(a, bind(x, code(t[0], (x,) + env)))

    p = code(q)
    return indices(bind("input t " + " ".join(params),
                        app("t", app("input", p, *([I] * len(params))))))


def uses(t, stack=()):
    """Count uses by binding site. Reject open terms and any redex."""
    if isinstance(t, int):
        stack[t][0] += 1
        return
    if len(t) == 1:
        count = [0]
        yield from uses(t[0], (count,) + stack)
        yield count[0]
    else:
        check(isinstance(t[0], int) or len(t[0]) == 2)
        for c in t:
            yield from uses(c, stack)


def lookup(t, path):
    for i in path:
        t = t[i]
    return t


def replace(t, path, v):
    if not path:
        return v
    i = path[0]
    return t[:i] + (replace(t[i], path[1:], v),) + t[i+1:]


def step(t, path):
    op, arg = lookup(t, path)
    check(len(op) == 1)
    u = replace(t, path, e001["subst"](op[0], arg))
    # Independently convert the whole source to distinct names and replay.
    check(u == e001["named_step"](t, path))
    return u


def head(t):
    path = ()
    while isinstance(t, tuple) and len(t) == 1:
        t, path = t[0], path + (0,)
    while isinstance(t, tuple) and len(t) == 2:
        if isinstance(t[0], tuple) and len(t[0]) == 1:
            return path
        t, path = t[0], path + (0,)
    raise TimeoutError("selected path stopped")


def follow(t, target, path=()):
    for k in range(LIMIT + 1):
        if lookup(t, path) == target:
            return t, k
        if k < LIMIT:
            t = step(t, path + head(lookup(t, path)))
    raise TimeoutError("step limit")


def render(tree, supply_s):
    if tree == "S":
        return supply_s
    if tree == "K":
        return K
    return tuple(render(x, supply_s) for x in tree)


def positions(tree, path=()):
    if tree == "S":
        yield path
    elif tree != "K":
        for i, t in enumerate(tree):
            yield from positions(t, path + (i,))


def test(tree):
    blocks, q, m = supply(tree)
    counts = Counter(uses(order_three(q)))
    check(counts[0] == counts[2] == 1 and max(counts) == 2)
    # V = d d is a finite pure beta fixture with V -> Q V.
    # It tests the open supply calculation, not the self-description.
    d = (app(q, (0, 0)),)
    v = app(d, d)
    w = step(step(app(m, v, v), (0,)), ())
    bw = lam(2, app(0, 1, 1, K, w))
    _, nv = follow(v, bw)
    z = app(w, L, I, I, I)
    rhs = app(render(tree, app(w, K)), app(w, app(K, I), I, I, I))
    t, cost = follow(z, rhs)
    t = step(t, (1, 0, 0, 0, 1))
    check(t[1] == z)
    cost += 1
    for path in positions(tree, (0,)):
        t, k = follow(t, S, path)
        cost += k
    check(t == app(render(tree, S), z))
    return {"tree": tree, "blocks": blocks, "binders": dict(counts),
            "v_to_bw": nv, "z_to_tree_z": cost}


def controls():
    check(step(app(K, I), ()) == L and I != L)
    # Copy one seed in an inert context. A change of either site leaves
    # the other one intact and cannot change the head to the identity.
    seed, omega = e001["seed"], e001["omega"]
    t = step(app((app(omega, 0, 0),), seed), ())
    check(e001["count"](t, seed) == 2)
    for path in [(0, 1), (1,)]:
        u = replace(t, path, lam(2, app(0, I)))
        check(u[0][0] == omega and e001["count"](u, seed) == 1)
    rows = [test(tree) for tree in ["K", "S", (("S", "K"), "K"),
                                    ("K", (("S", "K"), "K")), ("S", ("S", "S"))]]
    return {"status": "PASS", "limit_per_segment": LIMIT, "inert_copies": 2,
            "rows": rows}


if __name__ == "__main__":
    try:
        result = controls()
    except (TimeoutError, RecursionError, MemoryError) as e:
        result = {"status": "UNKNOWN", "reason": str(e)}
    print(json.dumps(result, sort_keys=True))
