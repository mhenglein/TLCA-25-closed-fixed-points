"""Checks for §§35–37, on finite operations and small β-reductions.

0,1 are hidden values. 2 acts like the identity binder, 3 like an
unsubstituted parameter. The tables check the cut argument only.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb

from cuts import redexes
from replay import at, nodes
from zero_power import I, K, O, app, beta, lam, stats, view

Z = -1


def act(op, x, y):
    if op == 0:
        return y if x == 2 else x
    if op == 1:
        return int(bool(x or y))
    if op == 2:
        return int(bool(x and y))
    return int(bool(x) != bool(y))


def apply(rows, values):
    return tuple(act(op, values[a], values[b]) for op, a, b in rows)


def acyclic(rows):
    for root in range(len(rows)):
        j = root
        for _ in range(len(rows)):
            if rows[j][0] != 0:
                break
            j = rows[j][1]
        else:
            return False
    return True


def expand(rows, root):
    cuts, labels = {}, {}

    def visit(i, p, path):
        if i in path:
            cuts[p] = p[:path.index(i)], i
        else:
            op, a, b = rows[i]
            labels[p] = op
            visit(a, p+(0,), path+(i,))
            visit(b, p+(1,), path+(i,))

    visit(root, (), ())
    return cuts, labels


def cut_trial(cuts, labels, values, expected, deepest=True):
    at_cut = dict.fromkeys(cuts, 0)

    def read(p):
        if p in at_cut:
            return at_cut[p]
        return act(labels[p], read(p+(0,)), read(p+(1,)))

    assert read(()) == 0
    saved = dict(at_cut)
    for p, (_, i) in cuts.items():
        at_cut[p] = values[-1-len(p)][i]
    assert read(()) == expected
    at_cut = saved
    for p in sorted(cuts, key=lambda p: len(cuts[p][0]), reverse=deepest):
        q, i = cuts[p]
        if read(q) != 0:
            return "already_changed"
        at_cut[p] = values[-1-len(p)][i]
        if read(q):
            t = at_cut[p]
            assert t != 0
            at_cut[p] = 3
            opened = read(q)
            if opened > 1:
                return "exposed"
            if deepest:
                stats["nontrivial"] += 1
                stats["binder_reply"] += t == 2
                stats["proper_ancestor"] += q != ()
            return "witness"
    assert not expected
    return "unchanged"


def table_tests():
    # In both arms the data are computed by ordinary iteration first.
    for m in range(1, 4):
        seq = list(range(m))
        vectors = list(product(range(3), repeat=m))
        for wiring in product(product(seq, repeat=2), repeat=m):
            # Every binary wiring and head pattern. Use each silent
            # operation uniformly on the non-head rows.
            for head in product((True, False), repeat=m):
                for silent in ((1,) if all(head) else (1, 2, 3)):
                    rows = tuple((0 if h else silent, j, k)
                                 for h, (j, k) in zip(head, wiring))
                    if not acyclic(rows):
                        stats["cyclic"] += 1
                        assert any(apply(rows, v) == v and 1 in v
                                   for v in product((0, 1), repeat=m))
                        continue
                    stats["acyclic"] += 1
                    trees = [expand(rows, i) for i in seq]
                    for v in vectors:
                        chain = [v]
                        for _ in seq:
                            chain.append(apply(rows, chain[-1]))
                        assert 2 not in chain[-1]
                        for i, val in enumerate(chain[-1]):
                            if not val:
                                continue
                            stats["root_hits"] += 1
                            assert cut_trial(*trees[i], chain, val) == "witness"
                            wrong = cut_trial(*trees[i], chain, val, False)
                            stats["reverse_"+wrong] += 1
                            stats["two_fixed"] += v == chain[1]
    assert stats["root_hits"] == stats["nontrivial"] > 0
    assert stats["reverse_exposed"] and stats["reverse_already_changed"]


def order_control():
    saved = stats.copy()
    # The same wire j can be repeated. This is the control in the note.
    rows = ((1, 1, 1), (0, 0, 1))
    chain = [(2, 2)]
    for _ in rows:
        chain.append(apply(rows, chain[-1]))
    assert cut_trial(*expand(rows, 0), chain, 1) == "witness"
    assert cut_trial(*expand(rows, 0), chain, 1, False) == "exposed"
    stats.clear()
    stats.update(saved)
    # v1 unfolds to Ω v1 v1. All comparisons below are by actual steps.
    h = lam(1, app(O, app(0, 0), app(0, 0)))
    v1 = app(h, h)
    v0 = app(O, v1)
    assert beta(v1, ()) == app(v0, v1)
    assert beta(app(O, app(I, v1)), (1,)) == v0
    assert beta(app(I, Z), ()) == Z
    assert not view(app(v0, Z), 1)
    assert not view(v1, 1)
    assert view(I, 1)
    assert beta(app(I, I), ()) == I


def heights():
    @lru_cache(None)
    def hidden(t):
        try:
            return int(not view(t, depth=1, fuel=50))
        except TimeoutError:
            stats["views_UNKNOWN"] += 1
            return 0

    def wrap(t, kind):
        if kind == 0:
            return app(lam(1, app(O, 0, 0)), t)
        if kind == 1:
            return app(lam(1, app(O, app(0, 0))), lam(1, app(t, 0)))
        if kind == 2:
            return app(lam(1, app(0, t)), app(K, O))
        return app(lam(1, app(O, 0, 0)), app(I, t))

    for n in range(1, 4):
        for choices in product(range(4), repeat=n):
            start = app(Z, I)
            for k in choices:
                start = wrap(start, k)
            seen, queue = set(), {start}
            for j in range(5):
                fresh = queue - seen
                seen.update(fresh)
                queue = set()
                for t in fresh:
                    marks = []
                    for p in nodes(t):
                        if at(t, p) == Z:
                            assert p and p[-1] == 0
                            call = p[:-1]
                            marks.append(call)
                            k = sum(hidden(at(t, call[:l])) for l in range(len(call)))
                            assert k >= n
                            stats["survivors"] += 1
                    stats["no_marks"] += not marks
                    stats["duplicated"] += len(marks) > 1
                    ps = [p for p in redexes(t) if at(t, p) != O]
                    if j == 4:
                        stats["later_UNKNOWN"] += bool(ps)
                    else:
                        for p in ps:
                            queue.add(beta(t, p))
                            stats["depth_steps"] += 1
            stats["depth_states"] += len(seen)
    assert stats["duplicated"] and stats["no_marks"]


def majority():
    # Independent exhaustive leaf count for order 3 and two rounds.
    for q in range(2, 6):
        arity = 2*q-1
        for n in range(1, 3 if q == 2 else 2):
            weights = Counter()
            for mask in product((0, 1), repeat=arity**n):
                row = mask
                while len(row) > 1:
                    row = tuple(int(sum(row[k:k+arity]) >= q)
                                for k in range(0, len(row), arity))
                if row[0]:
                    weights[sum(mask)] += 1
                stats["leaf_masks"] += 1
            assert min(weights) == q**n
            assert sum(weights.values()) == 2**(arity**n-1)
            assert weights[q**n] == comb(arity, q)**sum(q**j for j in range(n))


if __name__ == "__main__":
    order_control()
    table_tests()
    heights()
    majority()
    print(dict(sorted(stats.items())))
