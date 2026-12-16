"""Compare history substitutions and replay the duplication control."""
from collections import defaultdict, deque
from itertools import count, product
import json
from pathlib import Path
import runpy

lab = runpy.run_path(str(Path(__file__).resolve().parents[1] / "labelled-cut/trace.py"))
at, plain, depth, label, step, probe = (
    lab[k] for k in ("at", "plain", "depth", "label", "step", "probe"))
walk, app, lam, omega, need = (
    probe[k] for k in ("walk", "app", "lam", "omega", "need"))


def cancel(u, v):
    k = min(len(u), len(v))
    if u[:k] == v[:k]:
        return u[k:], v[k:]
    return None


def functional(x, y):
    """Is ker x contained in ker y? Letters are mapped to nonempty tuples."""
    need(x.keys() == y.keys() and all(x.values()) and all(y.values()), "alphabet")
    empty = ((), ())
    graph, reverse = defaultdict(list), defaultdict(list)
    seen, todo = {empty}, deque([empty])
    while todo:
        p = todo.popleft()
        l, r = p
        for i in x:
            q = cancel(l, r+x[i]) if l else cancel(l+x[i], r)
            if q is None:
                continue
            graph[p].append((q, ((), y[i]) if l else (y[i], ())))
            reverse[q].append(p)
            if q not in seen:
                seen.add(q)
                todo.append(q)
    core = {empty}
    todo.append(empty)
    while todo:
        for p in reverse[todo.popleft()]:
            if p not in core:
                core.add(p)
                todo.append(p)
    delay = {empty: empty}
    todo.append(empty)
    while todo:
        p = todo.popleft()
        l, r = delay[p]
        for q, (a, b) in graph[p]:
            if q not in core:
                continue
            d = cancel(l+a, r+b)
            if d is None or (q in delay and delay[q] != d):
                return False
            if q not in delay:
                todo.append(q)
                delay[q] = d
    return True


def parser_checks():
    # Exhaust all morphisms on two letters with lengths 1 or 2.
    ws = [(0,), (1,), (0, 0), (0, 1), (1, 0), (1, 1)]
    maps = [dict(enumerate(z)) for z in product(ws, repeat=2)]
    short = [s for n in range(1, 6) for s in product(range(2), repeat=n)]
    tables = [[sum((m[i] for i in s), ()) for s in short] for m in maps]
    ok = 0
    for i, x in enumerate(maps):
        for j, y in enumerate(maps):
            tab = {}
            finite = all(tab.setdefault(u, v) == v
                         for u, v in zip(tables[i], tables[j], strict=True))
            actual = functional(x, y)
            need(actual == finite, "two-letter sample")
            ok += actual
    # 0, 01, 10 has an ambiguity 0.10 = 01.0. Check a nontrivial
    # consistent assignment as well as an inconsistent one.
    z = {0: (0,), 1: (0, 1), 2: (1, 0)}
    good = {0: (7,), 1: (7, 5, 7), 2: (5, 7, 7)}
    need(functional(z, good), "recoding")
    need(not functional(z, {**good, 2: (5, 7)}), "different delay")
    return dict(two_letter=len(maps)**2, accepted=ok, three_letter=2)


def flat(w):
    for x in w:
        if isinstance(x, int):
            yield x
        else:
            yield x[0]
            yield from flat(x[1])
            yield "]"


def apply(h, w):
    return tuple(y for x in flat(w) for y in h[x])


def spelling(t, arm):
    h = {x: (x,) for x in ("A", "R", "]")}
    for p, _ in walk(plain(t)):
        h[at(t, p)[0][0]] = tuple(flat(at(arm, p)[0]))
    return h


def copies(n):
    # (lambda u h. h u u) Omega. Contract once in opposite copies.
    t = label(app(lam(2, app(0, 1, 1)), omega), count())
    dup = step(t, ())
    first, second = (0, 0, 1), (0, 1)
    left, right = step(dup, first), step(dup, second)
    need(plain(dup) == plain(left) == plain(right), "common target")
    v = label(plain(dup), count(100))
    x, y = spelling(v, left), spelling(v, right)
    need(not functional(x, y) and not functional(y, x), "global ambiguity")
    a, b = at(v, first), at(v, second)
    for term, h, k in ((a, y, x), (b, x, y)):
        alpha = {w[0] for w in lab["words"](term)} | {"A", "R", "]"}
        need(functional({j: h[j] for j in alpha}, {j: k[j] for j in alpha}),
             "local test")
    z = at(t, (1,))
    end = at(z, (0,))[0]
    need(end == at(dup, first+(0,))[0] == at(dup, second+(0,))[0], "anchor")
    for i in range(n):
        c, d = at(a, (0,))[0], at(b, (0,))[0]
        w = at(z, (0,))[0]
        need(max(depth(w).values()) == i, "height")
        a, b, z = step(a, ()), step(b, ()), step(z, ())
        u = at(z, (0,))[0]
        need(apply(x, c) == apply(y, d) == tuple(flat(u)), "larger")
        need(apply(y, c) == apply(x, d) == tuple(flat(w)), "smaller")
    return dict(peak=max(depth(u).values()), steps=3*n+3, edges=2*n,
                top_length=len(tuple(flat(u))), local=[True, True])


def stack(limit):
    # One strict block. Each column of the mask specifies which projection
    # retains the position. Choose the chronological orientation.
    tried = legal = tests = blocked = 0
    for n in range(2, limit+1):
        for mask in product(range(4), repeat=n):
            l, r = [], []
            for i, x in enumerate(mask):
                if x & 1:
                    l.append(i)
                if x & 2:
                    r.append(i)
                if i+1 < n and len(l) <= len(r):
                    break
            else:
                if len(l) != len(r):
                    continue
                shift = dict(zip(l, r, strict=True))
                rows, ix = [], {}
                for j in range(n):
                    if j not in ix:
                        row = [j]
                        while row[-1] in shift:
                            row.append(shift[row[-1]])
                        for k in row:
                            ix[k] = len(rows)
                        rows.append(row)
                for values in product((1, 2, 3), repeat=len(rows)):
                    h = [values[ix[k]] for k in range(n)]
                    if any(x > y+1 for x, y in zip(h, h[1:])):
                        continue
                    tried += 1
                    # Keep only the immediate first-pop survival rule.
                    pops = {k: h.index(v-1, k+1) for k, v in enumerate(h)
                            if v-1 in h[k+1:]}
                    if any((i in l and j not in l) or (i in r and j not in r)
                           for i, j in pops.items()):
                        blocked += 1
                        continue
                    legal += 1
                    for row in rows:
                        if len(row) <= 1:
                            continue
                        a = h[row[0]]
                        mins = [min(h[i:j]) for i, j in zip(row, row[1:]+[n])]
                        need(len(set(mins)) == 1, "inconsistent stack floors")
                        for b in range(mins[0], a):
                            f = [h.index(b, i+1) for i in row]
                            for u, v, j in zip(f, f[1:], row[1:]):
                                need(u < j and shift[u] == v, "pop order")
                                tests += 1
    return dict(arity_assignments=tried, rejected=blocked, surviving=legal,
                pop_matches=tests)


def scheduler(limit):
    def cons(y, r):
        lift = probe["old"]["lift"]
        return lam(2, app(0, lift(y, 2), lift(r, 2)))

    def mark(t, p, e):
        if not p:
            return lab["pref"]((-e,), t)
        w, v = t
        j = p[0]
        return w, v[:j]+(mark(v[j], p[1:], e),)+v[j+1:]

    c = lam(2, app(0, app(1, 1)))
    nil, ident = lam(2, 1), probe["I"]
    acc = lam(1, app(4, cons(1, 0)))
    more = lam(2, app(1, lam(1, app(6, 6, 5, 1, acc))))
    new = cons(2, app(0, cons(2, nil)))
    end = app(omega, app(3, 3, 2, new, ident))
    d = lam(4, app(1, end, more))
    t = label(app(d, d, app(c, c), nil, ident), count())
    rows, calls, last = [], [], []
    steps, checked = 0, 0
    history = {}
    for n in range(limit+1):
        ranks, events = [], []
        start = len(calls)
        for _ in range(60*(n+1)):
            x, p = plain(t), ()
            if x[0] == omega:
                break
            while not probe["redex"](x):
                x, p = x[0], p+(0,)
            a = len(p)+1
            steps += 1
            need(a <= 4 and (a == 4) == (x[0] == d), "largest arity")
            if x[0] == c or x[0] == d:
                w = at(t, p+(0,))[0]
                data = depth(w)
                if x[0] == d:
                    need(not calls or -calls[-1] in data, "driver transmission")
                    calls.append(steps)
                else:
                    need(a == 2, "cell arity")
                    i = len(ranks)
                    age = min(i, 2*n-1-i)
                    need(max(data.values()) == age, "cell age")
                    z = tuple(v for v in flat(w) if not isinstance(v, int) or v >= 0)
                    need(history.setdefault(age, z) == z, "ordered word")
                    for j, e in enumerate(last):
                        need((-e in data) == (i == j+1), "shift")
                        checked += 1
                    need(all(-e not in data for e in events), "within row")
                    ranks.append(age)
                    events.append(steps)
                t = mark(t, p+(0,), steps)
            t = step(t, p)
        else:
            raise AssertionError("scheduler fuel")
        need(len(events) == 2*n and len(calls)-start == 2*n+1, "pass length")
        rows.append(ranks)
        last = events
        t = at(t, (1,))
    return dict(rows=rows, calls=len(calls), adjacent_checks=checked, steps=steps)


if __name__ == "__main__":
    print(json.dumps(dict(parser=parser_checks(), join=copies(13), stack=stack(7),
                          cells=scheduler(5)),
                     sort_keys=True))
