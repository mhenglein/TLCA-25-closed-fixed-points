"""Ancestry in finite beta diagrams, with open terms and erased slots."""
from collections import Counter, defaultdict, deque
from itertools import combinations
from pathlib import Path
import json
import runpy

repo = Path(__file__).resolve().parents[2]
e = runpy.run_path(str(repo / "experiments/regular-separation/probe.py"))
one, walk, need, app, redex, I, K, omega = (
    e[k] for k in ("one", "walk", "need", "app", "redex", "I", "K", "omega"))
lift = e["old"]["lift"]
stats = Counter()


def at(t, p):
    for i in p:
        t = t[i]
    return t


def path(t, p):
    return tuple(k for k in range(len(p)) if len(at(t, p[:k])) == 2 and p[k] == 1)


def bound_sites(m, k=0, pos=()):
    if isinstance(m, int):
        if m == k:
            yield pos
    else:
        for i, c in enumerate(m):
            yield from bound_sites(c, k+(len(m) == 1), pos+(i,))


def labelled(t, weights, pos):
    # Preserve the original weight of each surviving node. Prefixes at a
    # variable and the result root are additive. No prefix is copied twice.
    stats["steps"] += 1
    u = one(t, pos)
    body = at(t, pos)[0][0]
    inserts = tuple(pos+v for v in bound_sites(body))
    if len(inserts) > 1:
        stats["duplicating"] += 1
    if any(len(at(t, pos[:j])) == 1 for j in range(len(pos))):
        stats["under_binder"] += 1
    values, inverse = {}, {}
    for p, _ in walk(u):
        if p[:len(pos)] != pos:
            values[p], inverse[p] = weights[p], None
            continue
        k = next((len(v) for v in inserts if p[:len(v)] == v), None)
        inverse[p] = k
        if k is None:
            w = weights[pos+(0, 0)+p[len(pos):]]
        else:
            w = weights[pos+(1,)+p[k:]]
            if len(p) == k:
                w += weights[pos+(0, 0)+p[len(pos):]]
        if p == pos:
            w += 1+weights[pos]+weights[pos+(0,)]
        values[p] = w
    return u, values, (t, pos, inverse)


def pull(step, p, widths):
    t, pos, inverse = step
    if p[:len(pos)] != pos:
        return p, widths
    k = inverse[p]
    if k is None:
        return pos+(0, 0)+p[len(pos):], widths
    j = pos.count(1)
    m = p[:k].count(1)
    return pos+(1,)+p[k:], widths[:j]+(sum(widths[j:m]),)+widths[m:]


def project(steps, p, w):
    spans = set()
    for step in (*reversed(steps), None):
        total = 0
        for value in w:
            spans.add((total, total+value))
            total += value
        if step:
            p, w = pull(step, p, w)
            need(len(w) == len(path(step[0], p)), "wrong number of right turns")
    return (p, w), spans


def crossing(spans):
    return any(a < c < b < d or c < a < d < b for (a, b), (c, d) in combinations(spans, 2))


def graph(src, depth):
    zero = dict.fromkeys((p for p, _ in walk(src)), 0)
    q = deque([(src, zero, ())])
    seen = defaultdict(dict)
    while q:
        t, weights, steps = q.popleft()
        key = (t, tuple(weights.items()))
        data = seen[key]
        for p, _ in walk(t):
            w = tuple(i % 3+1 for i in path(t, p))
            answer, spans = project(steps, p, w)
            if p in data:
                stats["duplicate_paths"] += 1
                old, union = data[p]
                need(answer == old, "projection disagreement")
                spans |= union
            need(not crossing(spans), "labelled crossing")
            data[p] = (answer, spans)
        if len(steps) < depth:
            for r, red in walk(t):
                if redex(red):
                    u, fresh, step = labelled(t, weights, r)
                    q.append((u, fresh, steps+(step,)))
    stats["labelled_endpoints"] += len(seen)


def wrap(t, n=1):
    for _ in range(n):
        t = (app(0, lift(t, 1)),)
    return t


def replay(src, paths):
    weights = dict.fromkeys((p for p, _ in walk(src)), 0)
    steps = []
    for pos in paths:
        src, weights, step = labelled(src, weights, pos)
        steps.append(step)
    return src, steps


def gate(h):
    # Simplify the pair and list to a single permanent wrapper. Preserve
    # the q D D q activation and final identity of (39).
    d = ((wrap(app(0, 1, 1, 0)),),)
    g = (wrap(app(0, d, d, 0)),)
    call = app(g, I)
    unprepared = app((wrap(app(g, 0), h),), I)
    ready = wrap(call, h)
    site = (0, 1)*h
    opened, steps = replay(unprepared, [(), site, site+(0, 1, 0, 0), site+(0, 1, 0)])
    need(opened == wrap(call, h+1), "gate activation")
    end = site+(0, 1, 1)
    (origin, bad), _ = project(steps, end, (1,)*(h+1)+(0,))
    (old, old_w), _ = project(steps[:1], site+(1,), (1,)*h+(0,))
    need(origin == old == (1,) and bad == (h+1,) and old_w == (h,), "absorption")
    need(not crossing({(0, h+1), (1, h+1)}), "nested countercontrol")
    need(steps[1][0] == ready, "preparation")
    (origin, good), _ = project(steps[1:], end, (1,)*(h+1)+(0,))
    need(origin == site+(1,) and good == (1,)*(h+1), "old operand")
    stats["absorption"] += 1
    # Also end at the output root, with the last unit inside the old
    # closed gate. The internal source address can be different.
    (origin, good), _ = project(steps[1:], end[:-1], (1,)*(h+1))
    need(origin[:len(site)] == site and good[:h] == (1,)*h and sum(good[h:]) == 1,
         "literal block did not isolate the final unit")
    stats["closed_block"] += 1


def run():
    twice = ((app(1, app(1, 0)),),)
    for t in (I, omega, app(I, 0), wrap(1), app((app(0, 0),), I)):
        graph(app(twice, app(I, I), t), 4)
        graph((app((app(0, 0),), (app(I, lift(t, 2), 0),)),), 4)
        graph(app((app(K, app(I, 0), app(0, 0)),), app(I, t)), 4)
        graph(app((app((app(0, 1, 0),), app(I, 0)),), t), 4)
    for h in range(2, 18):
        gate(h)
    print(json.dumps(stats, indent=2, sort_keys=True))


if __name__ == "__main__":
    run()
