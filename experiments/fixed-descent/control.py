"""Finite β checks for issue 71. Python 3.12, no random input or packages."""
from collections import deque
from hashlib import sha256
from pathlib import Path
import json
import platform


# An index is a variable. Unary tuples are binders, binary tuples applications.
def lam(n, t):
    for _ in range(n):
        t = (t,)
    return t


def app(f, *args):
    for a in args:
        f = (f, a)
    return f


def count(t, needle=None):
    return int(needle is None or t == needle) + (
        sum(count(c, needle) for c in t) if isinstance(t, tuple) else 0)


def lift(t, n, k=0):
    if isinstance(t, int):
        return t if t < k else t + n
    return tuple(lift(c, n, k + (len(t) == 1)) for c in t)


def subst(t, a, k=0):
    if isinstance(t, int):
        return lift(a, k) if t == k else t - (t > k)
    return tuple(subst(c, a, k + (len(t) == 1)) for c in t)


def steps(t, path=()):
    if isinstance(t, int):
        return
    if len(t) == 2 and isinstance(t[0], tuple) and len(t[0]) == 1:
        yield path, subst(t[0][0], t[1])
    for i, c in enumerate(t):
        for pos, v in steps(c, path + (i,)):
            yield pos, t[:i] + (v,) + t[i+1:]


# Independent path checker. Fresh names are distinct across the whole
# source, so substitution into this named representation cannot capture.
def named_step(t, path):
    def name(t, env=(), p="b"):
        if isinstance(t, int):
            return env[t] if t < len(env) else t - len(env)
        if len(t) == 1:
            return p, name(t[0], (p,) + env, p+"0"), None
        return tuple(name(c, env, p+str(i)) for i, c in enumerate(t))

    def replace(t, x, a):
        if not isinstance(t, tuple):
            return a if t == x else t
        if len(t) == 3:
            return t[0], replace(t[1], x, a), None
        return tuple(replace(c, x, a) for c in t)

    def fire(t, path):
        if not path:
            (x, body, _), a = t
            return replace(body, x, a)
        i = path[0] if len(t) == 2 else 1
        return t[:i] + (fire(t[i], path[1:]),) + t[i+1:]

    def index(t, env=()):
        if isinstance(t, int):
            return len(env) + t
        if isinstance(t, str):
            return env.index(t)
        if len(t) == 3:
            return (index(t[1], (t[0],) + env),)
        return tuple(index(c, env) for c in t)

    return index(fire(name(t), path))


def check(ok):
    if not ok:
        raise AssertionError("fixture or independently replayed endpoint differs")


def run(t, *paths):
    for p in paths:
        u = dict(steps(t))[p]
        check(u == named_step(t, p))
        t = u
    return t


def tag(i):
    t = 0
    for _ in range(i):
        t = (0, t)
    return (t,)


I, K = tag(0), lam(2, 1)
omega = (tag(1), tag(1))
J = lam(2, (1, 0))
S = lam(3, ((2, 0), (1, 0)))
decoder = lam(2, app(0, J, S, K, I, 1))
code_i = lam(4, 0)
# Exact C004 half for compile I at index 2.
half = lam(3, (0, app(2, 2, tag(2), decoder, code_i)))
seed = (half, half)


def regeneration(rounds):
    maker = ((I, half), half)
    # L = λu c.(λk.u u ((I V) V)) c. Free variable 0 tracks the old seed.
    arm = lam(2, ((app(2, 2, maker),), 0))
    start = app(arm, arm, seed)
    check(count(start, seed) == 1)
    for _ in range(rounds):
        live, old = start, app(arm, arm, 0)
        for p in [(0,), (), ()]:
            live, old = run(live, p), run(old, p)
        check(live == old == app(arm, arm, maker) and count(live, seed) == 0)
        check(run(live, (1, 0)) == start)
    return {"rounds": rounds, "steps_per_round": 4, "literal_seed_counts": [1, 0, 1]}


def explore(start, depth, predicate, cap=1000):
    todo = deque([(start, 0)])
    seen = {start}
    edges = 0
    while todo:
        t, d = todo.popleft()
        check(predicate(t))
        if d == depth:
            continue
        for p, u in steps(t):
            check(named_step(t, p) == u)
            edges += 1
            if u not in seen:
                if len(seen) == cap:
                    raise TimeoutError("vertex cap")
                seen.add(u)
                todo.append((u, d+1))
    return {"depth": depth, "vertices": len(seen), "edges": edges,
            "minimum_nodes": min(map(count, seen)), "outside_bound": "UNKNOWN"}


def free_at(t, k=0):
    if isinstance(t, int):
        return t == k
    return any(free_at(c, k + (len(t) == 1)) for c in t)


def repaint(t, replacement):
    # All subsets of copies of one particular seed.
    if t == seed:
        yield replacement
    if isinstance(t, int):
        yield t
    elif len(t) == 1:
        for x in repaint(t[0], replacement):
            yield (x,)
    else:
        for x in repaint(t[0], replacement):
            for y in repaint(t[1], replacement):
                yield x, y


def persistence():
    # Stress a closed side term that generates the tested seed. This one
    # represents compile I, not compile F. The ordinary proof allows either.
    side = ((I, half), half)
    d = lam(2, app(omega, side, app(1, 1, (K, 0))))
    x = (d, d)
    e = (app(omega, side, (0, 0)),)
    y = ((e, e),)
    fx = (app(omega, side, (x, (K, 0))),)
    fy = (app(omega, side, (y, (K, 0))),)
    check(run(x, ()) == fx and run(fy, (0, 1)) == run(y, (0,)))
    stats = {}
    for key, start, need, other in [("X", fx, True, y), ("Y", y, False, x)]:
        changes = set()
        replacement = lam(2, (0, other))

        def predicate(t):
            for q in repaint(t, replacement):
                changes.add(q)
                if free_at(q[0]) != need:
                    return False
            return True

        s = explore(start, 4, predicate)
        s["distinct_endpoints_after_changes"] = len(changes)
        check(len(changes) > s["vertices"])
        stats[key] = s
    return stats


def size_gap(n):
    q, m = tag(n), tag(n+9)
    e = lam(2, app(omega, I, app(1, 1, q)))
    t = (e, e)
    x = ((t, (0, m)),)
    out = (app(omega, I, (x, (K, 0))),)
    target = (app(omega, I, (t, 0)),)
    check(run(out, (0, 1), (0, 1, 1, 0), (0, 1, 1)) == target)
    # The two terms meet one layer later even though this endpoint is small.
    common = run(x, (0, 0), (0,))
    check(run(common, (0, 1, 0), (0, 1)) == run(target, (0, 1, 0), (0, 1)))
    s = explore(x, 8, lambda z: count(z) >= count(common))
    check(s["minimum_nodes"] == count(common))
    s.update(tag=n, output_nodes=count(target), gap=count(common)-count(target))
    check(s["gap"] == count(q)-1 > 0)
    return s


def fixtures():
    # Open arguments under another binder, a self-loop, and an eraser.
    check(run((K, 0), ()) == (1,))
    check(run(omega, ()) == omega)
    check(run(((I,), seed), ()) == I)
    check(run((I, K), ()) == K and I != K)
    check([(p, t) for p, t in steps(seed)] == [((), named_step(seed, ()))])
    return {"status": "PASS", "summary": "Exact paths and finite fixtures agree",
            "python": platform.python_version(), "vertex_cap_per_search": 1000,
            "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
            "regeneration": regeneration(8), "persistence": persistence(),
            "size_gaps": [size_gap(i) for i in (0, 2, 8, 20)]}


if __name__ == "__main__":
    try:
        result = fixtures()
    except (TimeoutError, RecursionError, MemoryError) as exc:
        result = {"status": "UNKNOWN", "summary": type(exc).__name__}
    print(json.dumps(result, sort_keys=True))
