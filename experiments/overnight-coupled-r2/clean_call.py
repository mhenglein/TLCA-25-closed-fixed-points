"""§93. Test the clean connected part of a surviving redex.

Each reduction uses actual de Bruijn substitution. The test only sees
positions, scope and the histories at the result, not a colour trace.
Run with Python 3.10+ on one thread.
"""
from collections import Counter
from itertools import count

from binder_history import active, fire, stats as histories
from box_words import number, plain, words
from check import ap, counts, i, lam, parse
from direct_words import find
from late_width import build, probe
from origin_cycles import at

seen = Counter()


def inner(word):
    out = set()
    for tag in word:
        if isinstance(tag, int):
            continue
        _, a = tag
        if len(a) == 1:
            out.add(a[0])
        else:
            s = inner(a)
            assert s
            out.update(s)
    return out


def view(t):
    nodes, edges, used, old = {}, set(), {}, {}

    def visit(u, p, env):
        w, v = u
        nodes[p] = w
        if isinstance(v, int):
            if v < len(env):
                used[p] = env[v]
            return
        if not lam(v) and lam(v[0][1]):
            old[p] = v[0][0]
        for k, y in enumerate(v):
            q = p + (k,)
            edges.add((p, q))
            visit(y, q, (p,)+env if lam(v) else env)

    visit(t, (), ())
    return nodes, edges, used, old


def inside(p, q):
    return p[:len(q)] == q


def check(t, start, expected=None):
    ns, edges, used, old = view(t)
    virgin, parents, bound, init = start
    orig = {p: w[-1] for p, w in ns.items()}
    for p, q in edges:
        if len(ns[q]) == 1:
            assert parents[orig[q]] == (orig[p], q[-1])
    for v, b in used.items():
        assert bound[orig[v]] == orig[b]
    for a, op in old.items():
        if len(op) != 1:
            continue
        c, = op
        g = orig[a]
        assert init[g] == c
        clean = {p for p, w in ns.items() if inner(w) <= {c}}
        for p in clean:
            if orig[p] <= g:
                assert len(ns[p]) == 1
        seen["prefix tests"] += 1
        # Disregard the word of the application itself. Crossing a tree
        # edge requires a clean child. A binding edge needs no such test.
        links = [(p, q) for p, q in edges if inside(p, a) and q in clean]
        links.extend((v, b) for v, b in used.items() if inside(b, a))
        reached = {a}
        while True:
            grow = reached | {y for p, q in links for x, y in ((p, q), (q, p))
                              if x in reached}
            if grow == reached:
                break
            reached = grow
        if a == () and expected:
            assert expected <= reached & clean
            seen["expected sites"] += len(expected)
        for p in clean:
            if p == a or not inside(p, a):
                continue
            if p in reached:
                assert len(ns[p]) == 1 and orig[p] in virgin
                seen["connected sites"] += 1
            elif len(ns[p]) != 1:
                seen["disconnected failures"] += 1
    return old


def initial(t):
    ns, edges, used, old = view(t)
    orig = {p: w[-1] for p, w in ns.items()}
    return (set(orig.values()), {orig[q]: (orig[p], q[-1]) for p, q in edges},
            {orig[v]: orig[b] for v, b in used.items()},
            {orig[p]: w[0] for p, w in old.items()})


def nested():
    # Copies from one source become nested. Test all orders up to
    # the stated small bound, keeping distinct paths to the same term.
    for body in ("y (z z) z", "z y (z z)", "z (y z) z", "y (z y)"):
        for frame in ("x x", "x (x x)", "x x x"):
            text = f"(λx.{frame}) (λy.(λz.{body}) (λw.w))"
            v = number(parse(text), count())
            start = initial(v)
            stack = [(v, 0)]
            while stack:
                u, n = stack.pop()
                redexes = check(u, start)
                if n < 4:
                    stack.extend((fire(u, p, []), n+1) for p in redexes)
    assert seen["disconnected failures"]


def replace(t, path, w):
    if not path:
        return w
    return tuple(replace(u, path[1:], w) if k == path[0] else u
                 for k, u in enumerate(t))

def fixtures(level):
    pending, gate = build(level)
    d = pending[0][1]
    locs = list(find(gate, d))
    assert len(locs) == 4
    raw = number(gate, count())
    places = list(view(raw)[0])
    _, sites, _ = active((0, 1), pending, gate)
    for b, mask in enumerate(sites):
        selected = {places[k] for k in mask}
        assert len(selected) == 29
        q = locs[2*b][:-3]
        call = plain(at(raw, q))
        assert call[0][0][1] == call[0][1] == d
        # A dirty root on the whole recursive call does not keep the
        # four active sites inside from being reached by binding edges.
        s = replace(gate, q, ap(i, call))
        v = number(s, count())
        u = fire(v, q, [])
        assert plain(u) == gate and inner(at(u, q)[0])
        assert q not in selected
        check(u, initial(v), selected)
        seen["dirty parents"] += 1
        # The same detour on a half affects its active outer binder.
        for path in locs[2*b:2*b+2]:
            s = replace(gate, path, ap(i, d))
            v = number(s, count())
            u = fire(v, path, [])
            assert plain(u) == gate
            names = set().union(*(inner(at(u, k)[0]) for k in selected))
            assert names == {at(v, path+(0,))[0][0]}
            assert names != {at(v, (0,))[0][0]}
            check(u, initial(v))
            # Fire the indicated old binder, rebase on the new term.
            check(raw, initial(raw), selected)
            seen["shortenings"] += 1
        for s, path in ((pending, (0, 0)), (ap(d, d, i), (0,))):
            v = number(s, count())
            u = fire(v, path, [])
            if s == pending:
                u = fire(u, (0,), [])
            assert plain(u) == gate
            names = set().union(*(inner(at(u, k)[0]) for k in selected))
            assert names == {at(v, path+(0,))[0][0]}
            check(u, initial(v))
            seen["shortenings"] += 1


if __name__ == "__main__":
    for m in (1, 2):
        probe(m)
        fixtures(m)
    nested()
    assert counts["standard and diagonal probes"] == 12
    print("PASS", seen, histories, "and 12 probes")
