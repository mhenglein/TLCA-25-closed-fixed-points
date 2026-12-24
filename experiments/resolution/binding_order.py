"""Finite controls for notes/resolution/binding-order.md.

Run with Python 3.12 and assertions enabled. Both examples follow the
unique operand of f. No termination or equality test is inferred.
"""
from functools import cache
from pathlib import Path
import sys

# Sibling module in the checkout, also when invoked with -I.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from persistent_cuts import Event, app, bundles, lam, trace  # noqa: E402


def cells(both=False):
    d = lam("d s a", app("s", app("d", "d", "a")))
    left = app(d, d, "x") if both else "x"
    z = lam("z x", app("f", app(left, app(d, d, app("z", "z")))))
    return app(z, z, app(z, z))


def stages():
    # r r n m a counts down m, then delivers the continuation at n+1.
    zero = lam("v w", "v")
    succ = lam("c v w", app("w", "c"))
    initial = lam("k", app("f", "k"))
    n1 = app(succ, "n")
    finish = app("a", app("r", "r", n1, n1, "a"))
    step = lam("l", app("r", "r", "n", "l", lam("y", app("a", "y"))))
    r = lam("r n m a", app("m", finish, step))
    return app(r, r, zero, zero, initial)


def replay(term, n):
    """Use literal substitution with marks, no machine environments.

    Values supplied here have no free names except f. The substitution
    therefore cannot capture a free name. A stored read is part of the
    value. Entering it marks every node it supplies, including the nodes
    at older suspended reads. A later substitution does not inherit the
    marks of the variable it replaces.
    """
    class Node:
        def __init__(self, kind, a, b=None, marks=()):
            self.kind, self.a, self.b, self.marks = kind, a, b, marks

    def build(t):
        if isinstance(t, str):
            return Node("var", t)
        k, a, b = t
        return Node(k, build(a) if k == "app" else a, build(b))

    def rewrite(t, variable=None, value=None, stamp=None):
        @cache
        def visit(t):
            k, a, b = t.kind, t.a, t.b
            if stamp is None:
                if k == "var":
                    return value if a == variable else t
                if k == "read" or (k == "abs" and a == variable):
                    return t
            if k == "app":
                a = visit(a)
            if k != "var":
                b = visit(b)
            return Node(k, a, b, t.marks + ((stamp,) if stamp else ()))
        result = visit(t)
        visit.cache_clear()
        return result

    events, stack, displays, births = [], [], [], {}
    t = build(term)
    while len(events) < 200_000:
        h, j, i = len(stack), len(displays), len(events)
        if t.kind == "app":
            births[i] = t.marks
            stack.append((i, t.b))
            events.append(Event("push", j, h))
            t = t.a
        elif t.kind == "abs":
            assert stack
            p, v = stack.pop()
            events.append(Event("pop", j, h, p, t.a))
            t = rewrite(t.b, t.a, Node("read", (p, t.a), v))
        elif t.kind == "read":
            p, name = t.a
            events.append(Event("use", j, h, p, name))
            t = rewrite(t.b, stamp=(p, i))
        else:
            assert t.kind == "var" and t.a == "f" and h == 1
            events.append(Event("show", j, h, label="f"))
            displays.append(t.marks)
            if j == n:
                return events, displays, births
            _, t = stack.pop()
    raise RuntimeError("trace budget exhausted")


def by_role(ev, groups, name, t):
    return [p for p, g in groups.items()
            if ev[p].time == t and ev[g[1]].label == name]


def dependencies(ev, groups):
    # For every bundled event, every push still waiting for its pop
    # is a direct successor (except the event's own push on a pop).
    parents = {p: set() for p in groups}
    waiting, at = [], {}
    for i, e in enumerate(ev):
        if e.kind == "show":
            assert len(waiting) == 1 and waiting[0] not in groups
            waiting = []
            continue
        if e.kind == "pop":
            assert waiting.pop() == e.source
        at[i] = tuple(waiting)
        source = i if e.kind == "push" else e.source
        if source in groups:
            assert all(groups[source][1] < groups[p][1] for p in waiting)
            parents[source].update(waiting)
        if e.kind == "push":
            waiting.append(i)
    return parents, at


def incomparable(row, parents):
    seen, todo = set(), list(row)
    while todo:
        for p in parents[todo.pop()]:
            if p not in seen:
                seen.add(p)
                todo.append(p)
    return seen.isdisjoint(row)


def finite_chain(n):
    payload = lam("k", app("f", "k"))
    args = [payload] + [lam("y", app(f"b{i}", "y")) for i in range(n)]
    d = lam("d", app(f"b{n}", app("d", "d")))
    term = app(d, d)
    for i in reversed(range(n + 1)):
        term = app(lam(f"b{i}", term), args[i])
    return term


def checked(term, n):
    ev, marks, births = replay(term, n)
    assert ev == trace(term, [0] * n)
    gs = bundles(ev)
    direct, at = dependencies(ev, gs)
    for j, trail in enumerate(marks):
        assert len(trail) == len(dict(trail))
        for p, u in trail:
            assert u in gs[p][2:] and ev[u].time <= j
    return ev, marks, gs, direct, at, births


def compare_births(varying, gs, direct, births, later):
    """Allow either orientation of an unequal selected lookup."""
    changes = 0
    for f in varying:
        assert dict(later)[f] > f
        older = {b for b in varying if b < f}
        for g, u in set(later).symmetric_difference(births[f]):
            if u >= f:
                continue
            hits = set(direct[g])
            todo = list(hits)
            while todo:
                for p in direct[todo.pop()]:
                    if p not in hits:
                        hits.add(p)
                        todo.append(p)
            assert any(u < gs[d][1] < f for d in hits & older)
            changes += 1
    return changes


def observe(term, n, mode):
    ev, marks, gs, direct, at, births = checked(term, n)
    is_stage = mode == "stages"
    chosen = "a" if is_stage else "d"
    total, widest = 0, 0
    for t in range(n + 1):
        ps = by_role(ev, gs, chosen, t)
        size = t + 1 if is_stage else max(0, (2 if mode == "both" else 1) * t - 1)
        assert len(ps) == size and incomparable(ps, direct)
        assert all(ev[p].height == (0 if is_stage else 2) for p in ps)
        if not is_stage:
            for p in ps:
                for u in range(p + 1, gs[p][1]):
                    earlier = ev[u].source
                    assert ev[u].kind == "use" and ev[earlier].time < t
                    assert ev[gs[earlier][1]].label == "d"
            assert not any(ev[gs[p][1]].label == "d" for p, _ in marks[t])
        if not ps:
            continue
        start = t if is_stage else t + 1
        assert all(len(gs[p]) == 2 + n + 1 - start for p in ps)
        widest = max(widest, len(ps))
        for j in range(start, n + 1):
            uses = [gs[p][2 + j - start] for p in ps]
            assert all(ev[u].time == j and ev[u].height == (1 if is_stage else 3)
                       for u in uses)
            assert uses == sorted(uses, reverse=is_stage or (j-t) % 2 == 1)
            for column in zip(*(at[u] for u in uses), strict=True):
                assert len(set(column)) == len(ps)
                order = sorted(column)
                assert all(gs[a][1] < b for a, b in zip(order, order[1:]))
            if is_stage:
                assert all((p, u) in marks[j] for p, u in zip(ps, uses, strict=True))
            total += len(ps)
    if is_stage:
        # All stored bindings, including those from previous stages, feed
        # this very display. Their selected reads occur newest first.
        for j in range(n + 1):
            hits = [p for p, u in marks[j] if ev[gs[p][1]].label == "a"]
            assert hits == sorted((p for p, g in gs.items()
                                   if ev[g[1]].label == "a" and ev[p].time <= j),
                                  reverse=True)
        varying = [p for p, g in gs.items() if ev[g[1]].label == "a"]
        changes = compare_births(varying, gs, direct, births, marks[-1])
        print("unequal earlier selections at births", changes)
        rs = [p for p, g in gs.items() if ev[g[1]].label == "r"]
        assert all(q in direct[p] for p, q in zip(rs, rs[1:]))
        assert rs == [p for p in gs if ev[p].height == 3]
        assert all(ev[p].height <= 3 for p in gs)
    else:
        zs = [p for p, g in gs.items() if ev[g[1]].label == "z"]
        assert len(zs) == n + 1
        assert all(zs[i+2] in direct[zs[i]] for i in range(len(zs)-2))
        assert all(ev[p].height != 1 or ev[gs[p][1]].label in {"s", "z"}
                   for p in gs)
    print(mode, "last depth", n, "events", len(ev), "max allocated", widest,
          "reads", total)


def comparison(size, depth):
    ev, marks, gs, direct, _, _ = checked(finite_chain(size), depth)
    target, target_ms, _, _, _, _ = checked(finite_chain(size - 1), depth)
    row = [p for p, g in gs.items() if ev[g[1]].label.startswith("b")]
    assert len(row) == size + 1 and incomparable(row, direct)
    # First deletion also removes k at every f. Last deletion removes
    # the outermost y call after specializing both copies of the loop.
    front, back = {row[0]}, {row[-1]}
    for j in range(depth + 1):
        front.update(by_role(ev, gs, "k", j))
        back.add(by_role(ev, gs, "y", j)[0])
        assert all((p, gs[p][j+2]) in marks[j] for p in row)

    def survivors(deleted):
        gone = {i for p in deleted for i in gs[p]}
        kept = [i for i in range(len(ev)) if i not in gone]
        ren = {v: i for i, v in enumerate(kept)}
        assert len(kept) == len(target)
        for i, e in zip(kept, target, strict=True):
            t = ev[i]
            assert (t.kind, t.time, t.height, ren.get(t.source, -1)) == (
                e.kind, e.time, e.height, e.source)
        for m, m1 in zip(marks, target_ms, strict=True):
            assert tuple((ren[p], ren[u]) for p, u in m if p in ren) == m1
        return kept

    h = dict(zip(survivors(front), survivors(back), strict=True))
    assert [h[p] for p in row[1:]] == row[:-1]
    for p, ds in direct.items():
        if p in h:
            assert all(q in h for q in ds)
            assert {h[q] for q in ds} == direct[h[p]]
            assert tuple(h[i] for i in gs[p]) == gs[h[p]]
    return len(h)


def indirect_controls():
    # Earlier uses than the marked birth can occur on either side.
    # After the first stop the self-application again selects a and b.
    w = lam("k", app("f", "k"))
    j = lam("i", app("a", app("i", "i")))
    t = lam("b", app(lam("a", app(j, j)), "b"))
    term = app(lam("g", app("g", t)), lam("v", app("v", w)))
    ev, marks, gs, direct, _, births = checked(term, 6)
    p = by_role(ev, gs, "a", 0)[0]
    b = by_role(ev, gs, "b", 0)[0]
    g = by_role(ev, gs, "g", 0)[0]
    v = by_role(ev, gs, "v", 0)[0]
    assert p == 8 and births[p] == ((v, 6),)
    assert (g, 3) in marks[0] and (g, 3) not in births[p]
    assert (v, 6) not in marks[0]
    assert b not in direct[g] and v in direct[g] and b in direct[v]
    assert 3 < 6 < gs[b][1] < p
    for m in marks:
        assert dict(m)[b] > dict(m)[p] > p
    assert compare_births([b, p], gs, direct, births, marks[-1]) >= 2

    # Disjoint push/pop intervals and no reads in the birth segment
    # do not suffice. The intervening c gives a -> c -> b.
    ident = lam("w", "w")
    term = app(lam("a c d", app("c", app("f", "f"), "a", "d")),
               ident, lam("b u v", app("f", app("u", "b"))), ident)
    ev, _, gs, direct, _, _ = checked(term, 1)
    a, c, b = [by_role(ev, gs, name, 0)[0] for name in ("a", "c", "b")]
    assert (a, gs[a][1], b, gs[b][1]) == (2, 3, 8, 10)
    assert all(len(gs[p]) == 3 and ev[gs[p][2]].time == 1 for p in (a, b))
    assert b not in direct[a] and c in direct[a] and b in direct[c]
    assert not incomparable([a, b], direct)
    print("two indirect paths, both orientations checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("replay needs assertions")
    indirect_controls()
    for name, program in (("one", cells()), ("both", cells(True)), ("stages", stages())):
        observe(program, 9, name)
    edges = [comparison(k, n) for k in range(1, 13) for n in (0, 1, 4, 9)]
    print("comparisons", len(edges), "matches", sum(edges))
