"""Checks for §15. Zero-based de Bruijn variables. A cut is a prefix length.

Check projected cut intervals using actual saving pushes. Compare with the
inverse position map separately. A missed display at a test cap is inconclusive.
"""
from bisect import bisect_right
from collections import Counter, namedtuple
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

from replay import at, nodes, step, origins

other = run_path(str(Path(__file__).resolve().parents[1] / "fixed-descent" / "control.py"))
named_step, app, lam = (other[k] for k in ("named_step", "app", "lam"))
stats = Counter()
I, D = (0,), ((0, 0),)
O = app(D, D)
E = lam(1, app(app(0, 0), app(0, 0)))
Evt = namedtuple("Visit", "pos height intervals owner kind")


def visits(t, cap):
    """One actual run. References in the intervals use this run's times."""
    p, env, stack, trail = (), (), [], ()
    for i in range(1, cap + 1):
        if isinstance(t, int):
            if t < 0:
                yield Evt(p, len(stack), trail, None, "head")
                break
            value, older, path, saved, ancestors = env[t]
            yield Evt(p, len(stack), trail, saved, "lookup")
            t, env, p, trail = value, older, path, ancestors+((saved, i),)
        elif len(t) == 2:
            yield Evt(p, len(stack), trail, None, "push")
            stack.append((t[1], env, p+(1,), i, trail))
            t, p = t[0], p+(0,)
        elif stack:
            yield Evt(p, len(stack), trail, None, "pop")
            env = (stack.pop(),) + env
            t, p = t[0], p+(0,)
        else:
            yield Evt(p, 0, trail, None, "display")
            break


def expand(words, seq):
    return [r for p in seq for r in words[p]]


def change(t, p):
    u = step(t, p)
    assert u == named_step(t, p)
    stats["steps"] += 1
    words = {}
    for q, ancestors in origins(t, p, u):
        # origins also reports the variable gate on proper descendants.
        start = (p, p+(0,)) if q == p else ()
        if len(ancestors) == 2 and ancestors[-1] != p+(1,):
            ancestors = ancestors[-1:]
        words[q] = start + ancestors
    return u, words


def path(t, ps):
    words = {q: [q] for q in nodes(t)}
    for p in ps:
        t, m = change(t, p)
        words = {q: expand(words, w) for q, w in m.items()}
    return t, words


def moved(intervals, times):
    return {(times[i-1], times[j-1]) for i, j in intervals}


def crosses(x, y):
    a, b = x
    c, d = y
    return a < c < b < d or c < a < d < b


def redexes(t):
    for p in nodes(t):
        s = at(t, p)
        if (isinstance(s, tuple) and len(s) == 2 and
                isinstance(s[0], tuple) and len(s[0]) == 1):
            yield p


def intervals(t, depth=3, cap=160):
    src = list(visits(t, cap))
    if src[-1].kind != "display":
        stats["truncated_sources_UNKNOWN"] += 1
    family = [set() for _ in src]

    def walk(s, trace, times, remaining):
        stats["arms"] += 1
        for cut in range(times[-1] if times else 0):
            k = bisect_right(times, cut)
            current = moved(trace[k].intervals, times)
            family[cut].update(current)
            stats["cuts"] += 1
            stats["intervals"] += len(current)
            assert all(j <= cut for i, j in current)
        if not remaining:
            return
        for r in redexes(s):
            if sum(1 for _ in nodes(s)) > 110:
                stats["omitted_edges_UNKNOWN"] += 1
                continue
            u, inverse = change(s, r)
            rest = []
            for ev, time in zip(trace, times):
                if ev.pos in (r, r+(0,)) or (ev.owner and trace[ev.owner-1].pos == r):
                    stats["deleted_"+ev.kind] += 1
                else:
                    rest.append(time)
            new = list(visits(u, len(rest)))
            assert len(new) == len(rest)
            old = []
            for x, time in zip(new, rest):
                old.extend(inverse[x.pos])
                assert times[len(old)-1] == time
            assert old == [e.pos for e in trace[:len(old)]]
            if trace and trace[-1].kind == "display":
                assert len(old) == len(trace) and new[-1].kind == "display"
            for cut in range(rest[-1] if rest else 0):
                i = bisect_right(times, cut)
                j = bisect_right(rest, cut)
                before = moved(trace[i].intervals, times)
                after = moved(new[j].intervals, rest)
                if times[i] != rest[j]:
                    stats["next_deleted"] += 1
                    stats["next_deleted_intervals"] += len(after)
                assert len(before-after) <= 1
                for a, b in after-before:
                    assert any(c < a < b < d for c, d in before-after)
                    stats["new_pieces"] += 1
            walk(u, new, rest, remaining-1)
    walk(t, src, list(range(1, len(src)+1)), depth)
    for pairs in family:
        for x, y in combinations(pairs, 2):
            assert not crosses(x, y)
            stats["comparisons"] += 1
    stats["sources"] += 1
    return family


@lru_cache(None)
def terms(n, d):
    if n == 1:
        return tuple(range(d))
    return (tuple((b,) for b in terms(n-1, d+1)) +
            tuple((a, b) for j in range(1, n-1)
                  for a in terms(j, d) for b in terms(n-j-1, d)))


def check_cuts():
    for n in range(2, 13):
        for t in terms(n, 0):
            if len(t) == 2:
                intervals(t)
    mixed = intervals(app(lam(2, app(0, 1)), I, I))
    assert any(crosses(x, y) for x, y in combinations(set().union(*mixed), 2))
    for t in [app(D, app(D, I)), app(D, app(I, O)), app(E, E),
              app(lam(1, app(0, 0, 0)), lam(1, app(0, I))),
              app(lam(2, app(0, 1, 0)), app(I, I), D)]:
        intervals(t, 4, 130)
    for check in ("new_pieces", "next_deleted_intervals", "comparisons"):
        assert stats[check] > 0


def skeleton(t, holes, p=()):
    if p in holes:
        return -1
    if isinstance(t, int):
        return t
    return tuple(skeleton(c, holes, p+(i,)) for i, c in enumerate(t))


def marked(g, x, script):
    r, holes, supplied = app(g, x), {(1,): []}, False
    for p in script:
        s, origins_map = change(r, p)
        if p+(0,) in holes:
            supplied = True
            holes = {}
        elif not supplied:
            inside = [q for q in holes if p[:len(q)] == q]
            if inside:
                q, = inside
                holes[q].append(p[len(q):])
            else:
                holes = {w: holes[v[-1]].copy()
                         for w, v in origins_map.items() if v[-1] in holes}
        r = s
    for q, ps in holes.items():
        assert at(r, q) == path(x, ps)[0]
    return r, None if supplied else holes


def balance(t, w):
    return sum(0 if isinstance(at(t, p), int) else 2*len(at(t, p))-3
               for p in w)


def data(x, script):
    u, b = path(x, script)
    depth = max(map(len, b))
    m = max(map(len, b.values()))
    limit = m
    for _ in range(depth):
        limit = m*(limit+1)
    return u, b, limit, m*(limit+1)


def compare(x, a, side, u, b, site, k, limit, cap, lifted):
    """Two clocks and a direct check in X, returning UNKNOWN at a test cap."""
    outer = expand(a, side)
    l = {p: a[site+p] for p in b}
    assert balance(x, outer) == k
    # Optional finite rejection, tested also with the lookup actually visited.
    hits = [(p, j) for p in b for j in range(1, len(b[p])-len(l[p]))
            if b[p][j:j+len(l[p])] == l[p] and balance(x, b[p][:j]) == k]
    v = []
    t, s = 0, len(outer)
    trace = list(visits(u, min(limit+1, cap)))
    for ev in trace:
        p = ev.pos
        if t + len(b[p]) > s + len(l[p]):
            assert (p, s-t) in hits
            d = b[p][:s-t]
            w = expand(b, v) + d
            assert w == outer + expand(l, v)
            direct = list(visits(x, len(w)+1))
            assert [e.pos for e in direct[:-1]] == w
            # Reconstruct the two projections of the indicated cut.
            assert len(v) <= limit and len(w) <= lifted
            assert ev.height <= p.count(0) + k*p.count(1)
            for i, j in ev.intervals:
                assert len(expand(b, v[:j])) <= len(outer)+len(expand(l, v[:i]))
            stats["changes"] += 1
            stats["pending"] += ev.height
            stats["right_edges"] += len(ev.intervals)
            return k, ev
        assert t+len(b[p]) < s+len(l[p])
        assert ev.kind != "display"
        v.append(p)
        t += len(b[p])
        s += len(l[p])
        if s > lifted:
            return 0, None
    if not hits or len(trace) == limit+1:
        return 0, None
    return "UNKNOWN", None


def classify(g, x, left, right, cap=350):
    r, a = path(x, left)
    target, holes = marked(g, x, right)
    assert target == r
    if holes is None:
        stats["consumed"] += 1
        for ev in visits(app(g, -1), cap):
            if ev.kind in ("head", "display"):
                return ev.height, None
        return "UNKNOWN", None
    if not holes:
        stats["erased"] += 1
        return 0, None
    plans = {p: data(x, steps) for p, steps in holes.items()}
    exterior = max(row[-1] for row in plans.values())
    side = []
    for ev in visits(skeleton(r, holes), min(cap, exterior+1)):
        if ev.kind == "display" or (ev.kind == "head" and not ev.height):
            stats["wrong_head"] += 1
            return 0, None
        if ev.kind == "head":
            u, b, limit, lifted = plans[ev.pos]
            return compare(x, a, side, u, b, ev.pos, ev.height, limit, cap, lifted)
        side.append(ev.pos)
    if len(side) > exterior:
        stats["exterior_overrun"] += 1
        return 0, None
    return "UNKNOWN", None


def tests():
    def test(g, x, left, right, expected):
        answer, ev = classify(g, x, left, right)
        stats["class_"+str(answer)] += 1
        assert answer == expected
        return ev

    test(lam(1, app(0, lam(1, D))), D, [], [(), (), ()], 1)
    test(lam(1, I), I, [], [()], 0)
    test(I, O, [], [()], 0)
    z = lam(1, app(O, app(0, 0)))
    test(O, app(z, z), [()], [], 0)
    test(D, app(E, E), [()], [()], 0)
    test(D, app(I, I), [], [(), (0,), (1,)], 1)
    test(D, app(I, I, app(I, I)), [], [(), (0, 0), (0, 1), (1, 0), (1, 1)], 1)

    # Opposite answers on joins with a stop AND a cycle in the earlier graph.
    graph = run_path(str(Path(__file__).resolve().parents[1]
                         / "pointed-decision" / "trace.py"))["graph"]
    normal = app(lam(1, app(0, app(0, I))), D)
    zero = app(lam(1, app(lam(1, app(1, 1)), app(0, I))), E)
    for x, a, b, expected in [
        (normal, [(), (), (0,), (1,)], [(), (), (0,), (1,), (0,), (1,)], 1),
        (zero, [(), (), ()], [(), (1,), (1, 0), (1,), ()], 0)
    ]:
        assert graph(x, a, b) == (1, True, True)
        test(D, x, a, [()]+[(i,)+p for i in range(2) for p in b], expected)

    for j, k in product(range(1, 13), range(1, 7)):
        g = lam(1, app(0, *([I]*k)))
        x = I
        for _ in range(j+1):
            x = app(g, x)
        b = [(1,)*j] + [(1,)*j+(0,)*i for i in reversed(range(k))]
        right = [(1,)+p for p in b]
        for a in ([], [()]):
            ev = test(g, x, a, right+a, k)
            assert ev.pos == (1,)*j and ev.height == j*k
            assert len(ev.intervals) == j
            stats["sharp"] += 1

    # Spurious overlap even at a visited site of U.
    q = lam(1, app(I, 0))
    h = lam(3, app(1, app(app(2, 2, 0, 0), app(2, 2, 0, 0))))
    x = app(lam(1, app(h, h, lam(1, app(app(1, I), 0)), 0)), q)
    b = [(), (0, 1, 0, 0), (0, 1, 0, 0)]
    a = b + [(0, 0), (0,), (), (), ()]
    u, bb = path(x, b)
    r, aa = path(x, a)
    assert u == app(h, h, q, q) and r == app(u, u)
    p = (0, 1, 0, 0)
    assert aa[(0,)+p] == [(1, 0, 0)] == bb[p][4:5]
    assert balance(x, bb[p][:4]) == 1 and balance(x, bb[p][5:]) == -1
    run = [e.pos for e in visits(u, 130)]
    i = run.index(p)
    assert len(expand(bb, run[:i]))+4 != len(aa[()])+len(expand(aa, [(0,)+s for s in run[:i]]))
    stats["spurious"] += 1


if __name__ == "__main__":
    check_cuts()
    tests()
    print(dict(sorted(stats.items())))
