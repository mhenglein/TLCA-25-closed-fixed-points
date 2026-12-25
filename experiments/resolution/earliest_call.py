"""Finite checks for the earliest difference between two marked histories.

Python 3.12 without -O. Choose the owner from the selection equation.
Recover the branching push and both direct edges from lexical parents.
A cut can disappear in a reduction. Its carried entries still project.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from first_choice import Walk, family
from walk_words import Limit, path, random_term, run


def ancestry(w, root, t):
    chain = [t]
    while t != root:
        t = w.prev[t]
        assert t >= root
        chain.append(t)
    return list(reversed(chain))


def first(w, a, b, ct):
    left, right = w.selected[a], w.selected[b]
    ds = [d for d, x in left.items() if d in right and x != right[d]]
    if not ds:
        return
    d = min(ds, key=left.get)
    x, y = left[d], right[d]
    assert w.ev[x].address != w.ev[y].address
    p, q = (ancestry(w, w.pop[d], z) for z in (x, y))
    j = next(i for i, t in enumerate(zip(p, q)) if t[0] != t[1])
    g = p[j - 1]
    assert p[j - 1] == q[j - 1] and w.ev[g].action == 'a'
    if q[j] == g + 1:
        p, q, left, right, x, y = q, p, right, left, y, x
    assert p[j] == g + 1 and w.ev[g + 1].address == w.ev[g].address + '0'
    assert g not in left and right[g] == q[j] - 1
    assert w.ev[q[j]].address == w.ev[g].address + '1'
    assert g == min(k for k in left.keys() ^ right.keys() if k > d)
    ct['common fork'] += 1
    ct['operator first'] += x < y
    ct['fork pending on operator use'] += g in w.pending[x]
    ct['other first'] += x > y
    # The earlier lookup has a pending frame chosen on the other reading.
    u, v, second = (x, y, right) if x < y else (y, x, left)
    wait = [r for r in w.pending[u] if r in second]
    assert len(wait) == 1
    r, = wait
    assert g <= r < u < w.pop[r] < second[r] < v
    ct['later pending witness'] += r > g
    return d, g, ds


def all_pairs(w, counts, bound=None):
    for i, j in combinations(range(len(w.ev)), 2):
        if bound is None or j == len(w.ev) - 1 or (i + j) % bound == 0:
            first(w, i, j, counts)
            first(w, j, i, counts)


def layers(script, out):
    items = [(out, list(range(len(out.ev))))]
    for t, r, _ in reversed(script):
        last = items[-1][0]
        ev = run(t, target=last.ev, deleted=r)
        kept = [i for i, e in enumerate(ev)
                if e.address != r and (e.owner < 0 or ev[e.owner].address != r)]
        assert len(kept) == len(last.ev)
        items.append((Walk(t, ev), kept))
    w = items[-1][0]
    ids = list(range(len(w.ev)))
    result = []
    for v, kept in reversed(items):
        result.append((v, ids))
        ids = [ids[x] for x in kept]
    return result


def deleted_group(w, t, u, paths, ct):
    got = first(w, t, u, ct)
    if got is None:
        return
    d, _, ds = got
    e = w.selected[t][d]
    if not w.pending[e]:
        ct['zero at first'] += 1
        return
    bottom = w.pending[e][0]
    group = {p for p in ds if w.pending[w.selected[t][p]][:1] == (bottom,)}
    option = [not (group & set(items[-1][1])) for items in paths]
    assert any(option)
    ct['lost group'] += 1
    ct['both paths lose group'] += all(option)
    for gone, items in zip(option, paths):
        if not gone:
            continue
        a, b = t, u
        for (cur, ids), (nxt, stay) in zip(items, items[1:]):
            # Standing still at deleted actions preserves the entire
            # selection at this cut, even if the marked action disappears.
            old = first(cur, a, b, ct)
            if old is None or ids[old[0]] not in group:
                break
            c, g, _ = old
            if ids[c] not in stay:
                assert ids[g] in stay
                ct['deletion with actual fork'] += 1
            keep = set(stay)
            m = {x: i for i, x in enumerate(stay)}

            def nextcut(i):
                j = sum(x < ids[i] for x in stay)
                assert {m[ids[p]]: m[ids[z]] for p, z in cur.selected[i].items()
                        if ids[p] in keep} == nxt.selected[j]
                return j

            a, b = nextcut(a), nextcut(b)


def paired(t, ps, qs, choices, ct):
    left, right = path(t, ps), path(t, qs)
    r = left[-1][2]
    assert r == right[-1][2]
    out = Walk(r, run(r, choices=choices))
    paths = [layers(script, out) for script in (left, right)]
    w = paths[0][0][0]
    assert w.ev == paths[1][0][0].ev
    side = [items[-1][1] for items in paths]
    assert all((l == r) == (e.action == "s")
               for l, r, e in zip(*side, out.ev))
    stops = [i for i, e in enumerate(w.ev) if e.action == "s"]
    for s, u in combinations(stops, 2):
        deleted_group(w, s, u, paths, ct)
        deleted_group(w, u, s, paths, ct)
    ct['script pairs'] += 1
    return w, paths


def examples():
    # Bind d = λk.f k. In (λs.s (d v)) d the operand use comes first.
    val = (("f", 0),)
    body = (((0, (1, "v")),), 0)
    t = ((body,), val)
    w = Walk(t, run(t, choices="11"))
    a, b = [i for i, e in enumerate(w.ev) if e.action == "s" and e.child]
    counts = Counter()
    fork = first(w, a, b, counts)
    assert counts["other first"] and counts["later pending witness"]
    print("operator use second", fork[:2], w.selected[a], w.selected[b])
    # Bind a = λs u.s (d u) (d u), then run a K₀ (a K₁ v).
    k0, k1 = ((1,),), ((0,),)
    av = ((((1, (2, 0)), (2, 0)),),)
    use = ((0, k0), ((0, k1), "v"))
    t = ((((use,), av),), val)
    w = Walk(t, run(t, choices="11"))
    a, b = [i for i, e in enumerate(w.ev) if e.action == "s" and e.child]
    counts = Counter()
    early, pivot, ds = first(w, a, b, counts)
    assert early == 2 and 0 in ds
    x, y = w.selected[a][0], w.selected[b][0]
    assert w.ev[x].address != w.ev[y].address
    p, q = (ancestry(w, w.pop[0], z) for z in (x, y))
    j = next(i for i, t in enumerate(zip(p, q)) if t[0] != t[1])
    assert p[j - 1] == 2 and all(w.ev[z].address.endswith("1") for z in (p[j], q[j]))
    print("choosing d instead", early, pivot, w.ev[x].address, w.ev[y].address, p[j], q[j])


def outside_control():
    """Positive readings alone do not imply a positive operand entry."""
    term, _, _ = family(2, 1, 2)
    w = Walk(term, run(term, choices="1" * 40))
    a, b = 24, 52
    d, g, _ = first(w, a, b, Counter())
    x, y = w.selected[a][d], w.selected[b][d]
    z = w.selected[b][g]
    assert (d, g, x, y, z) == (6, 8, 9, 37, 34)
    assert w.pending[x] and w.pending[y] and not w.pending[z]
    assert g not in w.selected[a] and g < x < a < z < y
    print("outside exclusion needed", g, x, a, z, y)


def lost_marks():
    """Project two marked pushes that both vanish before the minimum changes."""
    ident = (0,)
    depth = 8
    # let p0 = λz.f ((λi.z I) I) in let p1 = p0 in ... in p8 p8
    t = (0, 0)
    for _ in range(depth):
        t = ((t,), 0)
    value = (("f", (((1, ident),), ident)),)
    t = ((t,), value)
    script = path(t, ["101", "00" * depth])
    target = script[-1][2]
    stages = layers(script, Walk(target, run(target, choices="11")))
    w = stages[0][0]
    marks = [i for i, e in enumerate(w.ev) if e.action == "a" and e.address == "101"]
    assert marks == [30, 45]
    result = []
    for cur, ids in stages:
        cuts = [sum(i < m for i in ids) for m in marks]
        for m, j in zip(marks, cuts):
            assert {ids[p]: ids[x] for p, x in cur.selected[j].items()} == {
                p: x for p, x in w.selected[m].items() if p in ids
            }
        d, g, _ = first(cur, *cuts, Counter())
        result.append((cuts, ids[d], ids[g]))
    assert result == [([30, 45], 16, 18), ([30, 43], 16, 18), ([27, 39], 14, 18)]
    assert all(m not in stages[1][1] for m in marks)
    print("projected cuts, minimum and fork", result)


def trial(seed=251225, limit=18000):
    rng = random.Random(seed)
    counts = Counter()
    for _ in range(limit):
        t = random_term(rng, 6)
        try:
            w = Walk(t, run(t, rng=rng))
        except Limit:
            counts["unknown"] += 1
            continue
        counts["completed"] += 1
        all_pairs(w, counts, 5)
    return counts


def controls():
    counts = Counter()
    for d in range(1, 4):
        for n in range(1, 5):
            paired(*family(d, n, 2), "1" * 40, counts)
    return counts


if __name__ == "__main__":
    assert __debug__
    examples()
    outside_control()
    lost_marks()
    print("paired", dict(controls()))
    print("sampled", dict(trial()))
