"""Replay the clock arguments of §§234–237 on explicit common reducts.

Every β contraction in cuts.path is also computed by named substitution.
Finite prefixes are positive checks. They do not prove a permanent delay.
The finite label model at the end makes no computability claim.
"""
from bisect import bisect_right
from collections import Counter
from itertools import permutations, product

from cuts import I, O, app, lam, path, stats, visits
from replay import at

checked = Counter()
D = lam(2, app(0, app(1, 1, 0)))
t = app(D, D, I)    # Turing at I, with two steps to I t


def pre(j):
    u = t
    for _ in range(j):
        u = app(I, u)
    return u


def to_stage(m, keep, turns):
    # Erase I applications outside-in, allowing intervening retained ones.
    script, y = [], 0
    assert m == len(keep)
    for k in keep:
        if not k:
            script.append((1,)*y)
        y += k
    for _ in range(turns):
        p = (1,)*y
        script.extend([p+(0,), p])
        y += 1
    v, words = path(pre(m), script)
    assert v == pre(y)
    return v, words


def times(t0, table, seq, offset=0, prefix=()):
    clock, history = [offset], []
    for z in seq:
        part = table[prefix+z.pos]
        clock.append(clock[-1]+len(part))
        history.extend(part)
    actual = [ev.pos for ev in visits(t0, clock[-1])]
    assert actual[offset:] == history
    return clock


def edges(ev, v):
    # Reconstruct the path blocks from actual pushes and saved lookups.
    i, it = 0, iter(ev.intervals)
    for turn in ev.pos:
        if turn == 1:
            j, end = next(it)
            assert j == i+1
        else:
            end = i+1
        yield i, end
        i = end
    assert i == v and next(it, None) is None


def pair(m, left, right, d, p):
    b, l = sum(right), sum(left)
    q = d+b+p-l
    if q < 0:
        return
    x = pre(m)
    u, bp = to_stage(m, right, p)
    r, ap = to_stage(m, left, q)
    assert at(r, (1,)*d) == u
    # In R the right leading d identities are exterior to U. The two
    # tracked t occurrences start after l and d+b leading identities.
    cap = 160
    src = list(visits(x, cap))
    cut = next(i for i, ev in enumerate(src) if ev.pos == (1,)*m)
    inside = list(visits(u, cap))
    outside = list(visits(r, cap+3*d))
    assert cut == 3*m
    assert [ev.pos for ev in outside[3*d:]] == [(1,)*d+ev.pos for ev in inside]
    rt = times(x, ap, outside)
    A = rt[3*d:]
    B = times(x, bp, inside)
    a = A[0]
    M = max(len(w) for h in (ap, bp) for w in h.values())
    assert bisect_right(rt, cut)-1 == 3*l
    assert bisect_right(B, cut)-1 == 3*b
    assert B[3*b] <= cut < B[3*b+1]
    if rt[3*l] < cut:
        checked["exterior_deletions"] += 1
    # Query the nested occurrence by replacing the inner t by a free name.
    s = 0
    if l <= d+b:
        from_a = pre(q)
        for _ in range(d+b-l):
            from_a = from_a[1]
        assert from_a == pre(p)
        test = -1
        for _ in range(d+b-l):
            test = app(I, test)
        sim = list(visits(test, cap))
        assert sim[-1].kind == "head" and sim[-1].height == 0
        s = len(sim)-1
    checked["comparisons"] += 1
    checked["a_inside_b"] += int(l > d+b)
    checked["b_inside_a"] += int(l < d+b)
    checked["coincident"] += int(l == d+b)
    if l < d:
        assert a <= M*(2*s+1)
        checked["before_u"] += 1
    elif a == 0:
        checked["empty"] += 1
    elif any(y >= z for y, z in zip(B, A)):
        i = next(i for i, (y, z) in enumerate(zip(B, A)) if y >= z)
        v = i-1
        lim = 0
        for j, k in reversed(list(edges(inside[v], v))):
            assert B[k] <= A[j+1]
            assert v-j <= M*(v-k+1)
            lim = M*(lim+1)
        assert v <= lim and a <= (M-1)*(lim+1)
        checked["meeting"] += 1
    else:
        v = 3*(l-d)
        assert v <= 3*b <= v+s
        assert A[v] <= cut < B[3*b+1]
        lim = 0
        for i, j in reversed(list(edges(inside[v], v))):
            assert B[j] <= A[i+1]
            assert v-i <= 1+M*(v-j+s+1)
            lim = 1+M*(lim+s+1)
        assert v <= lim and a <= M*(lim+s+1)
        checked["unequal_projections"] += int(v < 3*b)
        checked["nested_bound"] += 1
    # Exercise (672) after advancing a common inner display. Check each
    # reached closed t descendant using the measured late cut on A.
    if d and all(y < z for y, z in zip(B, A)):
        for depth in range(b+p+1):
            n = 3*depth
            pos = (1,)*depth
            assert inside[n].pos == pos
            late = bisect_right(B, A[n])-1
            if late == cap:
                checked["late_cut_UNKNOWN"] += 1
                continue
            assert inside[late].pos[:depth] == pos
            earlier = inside[n].intervals
            assert inside[late].intervals[:len(earlier)] == earlier
            bound = 0
            for i, j in edges(inside[n], n):
                assert j <= B[j] <= A[i+1] <= a+M*(i+1)
                bound = a+M*(bound+1)
            assert n <= bound
            checked["forward"] += 1


def dormant():
    # A right-operand mark never used in the two-driver term. Erasing
    # the binder creates a pending application before the next stage.
    h = lam(2, app(1, 1, app(I, 0)))
    z = app(h, h, O)
    for _ in range(10):
        assert at(z, (0, 0)) == h
        assert [x.pos for x in visits(z, 40)].count((1,)) == 0
        after, _ = path(z, [(0,)])
        assert after[1] == z[1]
        z, _ = path(after, [()])
        checked["unused"] += 1
    # Root shell at I can instead really enter a closed zero.
    assert list(visits(app(I, O), 4))[-1].pos == (1,)
    # If the closedness assumption on the interior is dropped, an
    # empty-stack visit can jump back to an outside argument.
    tr = list(visits(app(lam(1, 0), t), 4))
    assert tr[2].kind == "lookup" and tr[3].pos == (1,)


def batches():
    # Old entries have binary membership. For i frozen hits, list every
    # possible match or fresh value compatible with (674).
    for k in range(6):
        for labels in product(range(2), repeat=k):
            for order in permutations([j for j, bit in enumerate(labels) if bit]):
                n = len(order)
                for i in range(k+1):
                    frozen = set(order[:i])
                    matches = [j for j, bit in enumerate(labels)
                               if bit == (i <= n and j not in frozen)]
                    if i == n:
                        assert not matches
                        checked["escape"] += 1
                    elif matches:
                        checked["other_guesses_can_hit"] += 1
                    # A term outside the list and outside N is consistent.
                    checked["rank_cases"] += 1


if __name__ == "__main__":
    for m in range(4):
        for choices in product(range(2), repeat=2*m):
            for d, p in product(range(4), repeat=2):
                pair(m, choices[:m], choices[m:], d, p)
    dormant()
    batches()
    for hit in ("meeting", "empty", "before_u", "nested_bound", "forward",
                "unequal_projections", "exterior_deletions", "a_inside_b",
                "b_inside_a", "coincident", "other_guesses_can_hit"):
        assert checked[hit]
    print(dict(sorted(checked.items())), "contractions", stats["steps"])
