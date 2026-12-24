"""Check delayed label residues, layer origins and selective replay (Python 3.12)."""
import json
from collections import Counter
from itertools import product

from background_check import (DELTA, I, OMEGA, ap, counts, head, inst, isapp,
                              islam, lam, paths, shift, steps, walk)
from carried_check import terms
from sites_check import free, insert, normal_or_binder, paint, parallel


def code(t):
    if islam(t):
        return (shift((code(t[0]),), 1),)
    if isapp(t):
        return ap(code(t[0]), "c", code(t[1]))
    return t


def label(t):
    return lam("c", code(t))


def read(t):
    if islam(t):
        u = inst(t[0], "UNUSED")
        assert islam(u) and not paths(u, "UNUSED")
        return (read(u[0]),)
    if isapp(t):
        a, b = t
        if islam(a):                       # dummy step already taken
            return (read(a[0]),), read(b)
        assert isapp(a) and a[1] == "c"
        return read(a[0]), read(b)
    assert isinstance(t, int)
    return t


def decode(t):
    assert islam(t)
    return read(inst(t[0], "c"))


K = lam("a b", "a")
GROW = lam("v", ap("v", "v", ap("v", "v")))
labels = (I, K, DELTA, OMEGA, ap(I, OMEGA), ap(GROW, GROW),
          ap(K, lam("x y", ap("y", "x", OMEGA)), ap(I, I)),
          lam("x y", ap(lam("u", ap("y", "u", "u")), ap(I, "x"))))


def codes():
    c = Counter()
    small = [t for n in range(2, 9) for t in terms(n) if not free(t)]
    for t in small + list(labels):
        enc = label(t)
        assert decode(enc) == t and not free(enc)
        c["inputs"] += 1
        for v in steps(t):
            assert any(label(v) in steps(u) for u in steps(enc))
            c["simulated_beta"] += 1
        for r in parallel(enc):
            assert decode(r) in parallel(t)
            c["rounds"] += 1
        graph, edges = walk(enc, lambda x: None, bound=5, cap=10000)
        for u in graph:
            a = decode(u)
            normal_or_binder(u, 100)
            for v in steps(u):
                b = decode(v)
                assert a == b or b in steps(a)
        c["residues"] += len(graph)
        c["edges"] += edges
    return dict(c)


def driver(k, v, q):
    # With q=None the last step returns to the start without any F layer.
    params = " ".join("u"+str(i) for i in range(k))
    restart = ap("h", "s", *([I]*k), "s", "v", "h")
    body = restart if q is None else ap("h", q, I, restart)
    p = lam(params+" s v h", body)
    assert not free(p) and not steps(p)
    return ap(I, p, *([I]*k), p, v, I)


def stages(k, v, q):
    t = driver(k, v, q)
    rows = [t]
    for _ in range(k+4):
        rows.append(head(rows[-1]))
    assert rows[-1] == (t if q is None else ap(I, q, I, t))
    return rows


def visible(t):
    a = t[0]
    return a[1] if isapp(a) else a[0][1][0][1]


def delayed(q):
    c, seen = Counter(), {}
    for k in (0, 1, 3, 9):
        for t in labels:
            v = label(t)
            rows = stages(k, v, q)
            for j, r in enumerate(rows[:-1]):
                assert visible(r) == v
                for part in r:
                    normal_or_binder(part, 100)
                assert seen.setdefault(r, (k, j, t)) == (k, j, t)
                expected = {stages(k, w, q)[i] for w in parallel(v) for i in (j, j+1)}
                assert parallel(r) == expected
                c["pending"] += 1
                c["parallel_targets"] += len(expected)
                c["change_and_advance"] += len(parallel(v))-1
    return dict(c)


def compare(q):
    g = ap(I, q, I, "z")
    grid = Counter()
    exteriors, edges = walk(g, lambda u: None, cap=2000)
    grid.update(exteriors=len(exteriors), edges=edges)
    for u in exteriors:
        marks = []
        names = paint(u, marks)
        assert marks and head(u) is not None and len(marks) <= 3
        for v in parallel(names):
            for x in marks:
                grid["copy"] += len(paths(v, x)) > 1
                grid["erase"] += not paths(v, x)
        for k in (0, 2):
            w = label(ap(I, OMEGA))
            rows = stages(k, w, q)
            # Different ages in different calls. Check by projecting old
            # calls, and independently by enumerating the whole closed step.
            for i in range(k+4):
                args = [rows[(i+j) % (k+4)] for j, _ in enumerate(marks)]
                t = insert(names, dict(zip(marks, args)))
                assert head(t) == insert(head(names), dict(zip(marks, args)))
                pools = [parallel(a) for a in args]
                independent = {insert(v, dict(zip(marks, ys)))
                               for v in parallel(names) for ys in product(*pools)}
                assert independent == parallel(t)
                grid["terms"] += 1
                grid["targets"] += len(independent)
    return dict(grid)


def replay(q):
    # An old zero advances through release BEFORE it is copied under a binder.
    # Keep one copy at birth. Use a new site deep in its surplus sibling.
    c = Counter()
    for k in (0, 2, 7):
        v = label(ap(I, OMEGA))
        rows = stages(k, v, q)
        source = rows[0]
        outer = lam("x b", ap("b", "x", ap("b", "x")))
        pair = lambda x, y: lam("b", ap("b", x, ap("b", y)))

        def cut(z):
            return ap(I, q, I, z)
        for n in range(1, 6):
            old = source
            path = [source]
            for d in range(n):
                for r in rows[1:]:
                    piece = r
                    for _ in range(d):
                        piece = cut(piece)
                    assert piece in steps(path[-1])
                    path.append(piece)
                old = cut(old)
                assert path[-1] == old
            trial = [ap(outer, u) for u in path] + [pair(old, old)]
            held = [ap(outer, source)] + [pair(source, u) for u in path]
            catch = [pair(u, old) for u in path]
            assert held[0] == trial[0] and held[-1] == catch[0] and catch[-1] == trial[-1]
            for track in (trial, held, catch):
                assert all(b in steps(a) for a, b in zip(track, track[1:]))
                c["steps"] += len(track)-1
            assert held[-1][0][0][1] == source and held[-1][0][1][1] == old
            c["paths"] += 1
            c["max_size"] = max(c["max_size"], counts(held[-1]))
    return dict(c)


if __name__ == "__main__":
    op = ap("h", DELTA, DELTA)
    cases = dict(
        plain=ap(op, "x"),
        copied=ap(op, ap("h", DELTA, "x")),
        erased=ap(op, ap("h", K, "x", "x")),
        under=ap(op, lam("b", ap("h", lam("u", ap("b", "u", "u")), "x"))))
    qs = {name: lam("h x", u) for name, u in cases.items()}
    comparison = {name: compare(q) for name, q in qs.items()}
    assert comparison["copied"]["copy"] and comparison["erased"]["erase"]
    print(json.dumps(dict(codes=codes(), controls=comparison, delayed=delayed(qs["under"]),
                          replay=replay(qs["copied"])), indent=2, sort_keys=True))
