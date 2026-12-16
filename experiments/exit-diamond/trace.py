"""Finite adversarial checks for lexical intervals. No search bound is a proof."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import runpy

repo = Path(__file__).resolve().parents[2]
engine = runpy.run_path(str(repo / "experiments/regular-separation/probe.py"))
one, app, lam, need, walk, redex, I, K, omega = (
    engine[k] for k in ("one", "app", "lam", "need", "walk", "redex", "I", "K", "omega"))
lift = engine["old"]["lift"]
f, x = 0, 1
stats = Counter()


def chain(n, a=x, head=f):
    for _ in range(n):
        a = app(head, a)
    return a


def machine(t, limit=5000):
    # Each saved operand closes over the specific push visit allocating it.
    env = stack = ()
    p, spans, n = (), (), 0
    for _ in range(limit):
        if isinstance(t, int):
            if t < len(env):
                saved = env[t]
                stats["lookups"] += 1
            elif t == len(env):
                need(len(stack) == 1, "nonunary output")
                n += 1
                saved, stack = stack[0], ()
            else:
                need(t == len(env)+1 and not stack, "not terminal x")
                need(sum(b-a for a, b in spans) == n, "span sum")
                need(len(spans) == sum(p), "lexical right depth")
                return n, p, spans
            t, env, p, spans, start = saved
            spans += ((start, n),)
        elif len(t) == 2:
            stack = ((t[1], env, p+(1,), spans, n),) + stack
            p += (0,)
            t = t[0]
        else:
            need(stack, "unexpected binder")
            env, stack = (stack[0],)+env, stack[1:]
            p += (0,)
            t = t[0]
    raise AssertionError("explicit machine fuel exhausted")


def normal_order(t):
    for _ in range(250):
        yield t
        pos = next((p for p, u in walk(t) if redex(u)), None)
        if pos is None:
            return
        stats["checked_beta"] += 1
        t = one(t, pos)
    raise AssertionError("normal-order fuel exhausted")


def separate(t, env=0, p=()):
    # Tag each free x independently, then use ordinary normal-order beta.
    if isinstance(t, int):
        return t if t != env+x else env+2+int("1"+"".join(map(str, p)), 2)
    return tuple(separate(u, env+(len(t) == 1), p+(i,)) for i, u in enumerate(t))


def graph(t, depth):
    order = list(normal_order(t))
    n = machine(t)[0]
    need(order[-1] == chain(n), "normal form differs")
    frontier = {t}
    nodes = set(order)
    edges = []
    seen = set()
    for _ in range(depth):
        nxt = set()
        for v in frontier:
            for p, r in walk(v):
                if redex(r):
                    w = one(v, p)
                    edges.append((v, w))
                    nxt.add(w)
                    stats["checked_beta"] += 1
                    if any(len(dict(walk(v))[p[:j]]) == 1 for j in range(len(p))):
                        stats["under_binder"] += 1
        seen |= frontier
        frontier = nxt-seen
        nodes |= nxt
    runs = {}
    for u in nodes:
        k, p, spans = machine(u)
        witness = 2+int("1"+"".join(map(str, p)), 2)
        need(k == n and list(normal_order(separate(u)))[-1] == chain(n, witness),
             "independent exit differs")
        runs[u] = spans
        stats["zeros"] += sum(i == j for i, j in spans)
    for v, w in edges:
        before, after = runs[v], runs[w]
        need(before == after or any(
            after[:k] == before[:k] and after[len(after)-len(before)+k+1:] == before[k+1:]
            and len(after) >= len(before)-1
            for k in range(len(before))), "not a one-piece refinement")
    family = {z for u in order for z in runs[u]}
    need(all(set(s) <= family for s in runs.values()), "outside normal-order family")
    for (a, b), (c, d) in combinations(family, 2):
        need(not (a < c < b < d or c < a < d < b), "crossing")
        stats["pairs"] += 1
    stats["graphs"] += 1
    stats["nodes"] += len(nodes)
    stats["edges"] += len(edges)
    stats["maximum_width"] = max([stats["maximum_width"]]+[b-a for a, b in family])
    return runs


def square(h):
    # Both paths consume a long selected application. B retains an extra copy.
    def e(t):
        return app((chain(h, 0, 1),), t)

    def hide(t):
        return app(K, t, app(K, I, e(x)))

    def c(t):
        return app((app(K, app(1, 0), app(K, I, 0)),), t)

    a = c(c(hide(e(app(f, x)))))
    u = c(hide(chain(h+1)))
    b = c(app(K, chain(h+2), app(K, I, e(app(f, x)))))

    def fire(t, pos, number):
        for _ in range(number):
            t = one(t, pos)
            stats["checked_beta"] += 1
        return t

    def drop(t, pos):
        return fire(fire(t, pos+(0,), 1), pos, 1)

    left = drop(fire(a, (), 1), ())
    need(fire(left, (1, 1, 0, 1), 1) == app(f, u), "left arm")
    right = fire(a, (1,), 1)
    right = drop(right, (1, 0, 1, 1))
    right = fire(right, (1, 0, 1, 1), 1)
    right = drop(right, (1, 1, 1))
    need(right == b, "right arm")
    n, _, raw = machine(a)
    m, p, body = machine(u)
    need(n == h+3 == m+1 and any(j-i == h for i, j in raw), "long initial edge")
    need(machine(b)[2] == body+((m, m+1),), "suffix")
    need(machine(app(f, u))[2] == ((0, 1),)+tuple((i+1, j+1) for i, j in body), "prefix")
    need(all(j-i <= 1 for i, j in body) and n <= 1+sum(p), "shift bound")
    stats["squares"] += 1


def run():
    for h in range(2, 20):
        square(h)
    # Exact sharpness for any shift d. Each argument emits d copies of f.
    for d, length in product(range(1, 5), range(1, 7)):
        step = (chain(d, 0, 1),)
        t = chain(length, x, step)
        # A literal common source for both shifts, reducing leftmost or innermost.
        src = app(step, t)
        need(one(src, ()) == chain(d, t), "left shift")
        need(one(src, (1,)*length) == chain(length, chain(d), step), "right shift")
        stats["checked_beta"] += 2
        need(machine(t)[2] == tuple((j*d, (j+1)*d) for j in range(length)), "sharp")
        stats["sharp"] += 1
        graph(src, 4)
    # Pending applications, under binders, many visits to one static push.
    twice = lam(2, app(1, app(1, 0)))
    for h, j in product(range(1, 4), range(3)):
        a = (chain(h, 0, 1),)
        z = chain(j, x, I)
        graph(app(twice, app(twice, a), z), 5)
        graph(app((app(0, app(0, app(0, lift(z, 1)))),), app(I, a)), 5)
        graph(app((chain(h, app(0, K, lift(z, 1), I), 1),), I), 4)
        graph(app(K, app(twice, a, z), omega), 4)
        # Operand entered with a nonempty stack, using a local binder.
        graph(app((chain(h, app(0, I), 1),),
                  (app(0, chain(j, 2, 1)),)), 5)
        graph(app(twice, (chain(h, app(K, 0, 2), 1),), z), 5)
    print(json.dumps(stats, indent=2, sort_keys=True))


if __name__ == "__main__":
    run()
