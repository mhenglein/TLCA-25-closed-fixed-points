"""State words, active delayed halves and the open count in the two-state test."""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from random import Random

from background_check import (I, OMEGA, ap, complete, counts, head, inst, isapp,
                              islam, lam, paths, reach, steps, swap, walk)
from nested_check import Q
from refined_check import J, sample, tree
from sites_check import free, insert, parallel
from zeros_check import follow, replace

K = lam("i k", "i")
codes = (I, K)
states = tuple(ap("a", c, "s") for c in codes)


def view(t, name):
    assert islam(t)
    return inst(t[0], name)


def spine(t):
    args = []
    while isapp(t):
        t, x = t
        args.append(x)
    return t, args[::-1]


def under(t, sub, val):
    if t == sub:
        return val
    if not isinstance(t, tuple):
        return t
    return tuple(under(u, sub, val) for u in t)


def specialize(t, state):
    return insert(t, {"s": state})


def unspecialize(t, state):
    source = under(t, state, "s")
    assert paths(source, "s") and not paths(source, "a")
    assert specialize(source, state) == t
    assert not free(specialize(source, I))
    return source


@lru_cache(maxsize=None)
def terms(n, depth=0):
    if n == 1:
        return ["s", *range(depth)]
    return [(p,) for p in terms(n-1, depth+1)] + [
        (u, v) for i in range(1, n-1)
        for u, v in product(terms(i, depth), terms(n-1-i, depth))]


def state_test():
    choices = states + (ap("a", "s"), ap("a", lam("w", ap("w", "s")), "s"))
    seen = set()
    total = targets = many = nontrivial = 0
    for n in range(1, 8):
        for t in terms(n):
            if not paths(t, "s"):
                continue
            total += 1
            many += int(len(paths(t, "s")) > 1)
            for v in choices:
                u = specialize(t, v)
                assert unspecialize(u, v) == t
                assert u not in seen
                seen.add(u)
                assert parallel(u) == {specialize(q, v) for q in parallel(t)}
                assert tuple(specialize(q, v) for q in steps(t)) == steps(u)
                assert complete(u) == specialize(complete(t), v)
                targets += len(parallel(u))
                nontrivial += len(steps(u))
    # Negative controls. Bad patterns can be temporary, active, or comparable.
    temp = ap(lam("b", ap("b", "s", "a")), K)
    active = ap(lam("u", ap("u", "s", "a")), K)
    assert reach(temp, "s", 4) == reach(active, "s", 4) == 3
    assert not steps(active[0]) and paths(active[0], "s") and paths(active[0], "a")
    assert head(specialize(ap("s", "s"), I)) == I
    assert not steps(ap("s", "s"))
    w = ap("a", "s")
    assert specialize(ap("s", I), w) == specialize("s", ap(w, I))
    return dict(templates=total, repeated_state=many, images=len(seen), parallel=targets,
                contractions=nontrivial, max_nodes=7, nonrigid_and_overlap_controls=True)


def blocker(t):
    # In the opened body of a binder all s-bearing, b-free pieces are normal.
    def test(u):
        if not isinstance(u, tuple):
            return u == "s", u == "b", int(u == "s")
        fields = [test(v) for v in u]
        s = any(k[0] for k in fields)
        b = any(k[1] for k in fields)
        if s and not b:
            assert not steps(u)
        return s, b, int(s and not b)+sum(k[2] for k in fields)
    return test(t)[2]


def elem(x, y):
    return lam("c", ap("c", ap(lam("w", lam("h", ap("h", "w", "w"))), x),
                       y, ap("a", "s"), ap(K, I, ap(x, I))))


def label(k, t, outer):
    half = ap("d", *([I]*k), "d", t)
    names = " ".join(["u"+str(i) for i in range(k)] + ["d", "r", "s", "a"])
    d = lam(names, outer(*(ap(half, v) for v in states)))
    return ap(d, *([I]*k), d, t)


def exposed(x, outer):
    return lam("a", outer(*(ap(x, v) for v in states)))


def inspect(t, k, tags, bins):
    assert paths(t, "s") and not free(specialize(t, I))
    h, xs = spine(t)
    assert islam(h) and len(xs) <= k+3
    bins["spine_"+str(len(xs))] += 1
    if xs:
        assert xs[-1] == "s" and not free(t[0])
        if len(xs) >= 2:
            assert xs[-2] in tags
        if len(xs) >= 3:
            assert xs[:-3] == [I]*(len(xs)-3)
            return
        if len(xs) == 2:
            h = view(h, "r")
            assert not paths(h, "r")
        h = view(h, "s")
    body = view(h, "a")
    bins["proper_checks"] += blocker(view(h, "b"))
    fn, rest = spine(view(body, "c"))
    assert fn == "c" and len(rest) == 4 and rest[2] == ap("a", "s")
    first, y, _, unused = rest
    assert y != "s"
    if islam(first):
        a, b = view(first, "h")
        assert a[0] == "h"
        children = [(a[1], states[0]), (b, states[0])]
        bins["two_live"] += 1
    else:
        assert isapp(first) and first[0] == lam("w", lam("h", ap("h", "w", "w")))
        children = [(first[1], states[0])]
    if unused == I:
        bins["erased"] += 1
    else:
        assert isapp(unused) and unused[0] in (ap(K, I), lam("u", I))
        if islam(unused[1]):
            bins["dead_crossing"] += 1
    for (u, v) in children+[(y, states[1])]:
        child = unspecialize(u, v)
        assert counts(child) < counts(t)
        inspect(child, k, tags, bins)


def delays():
    rng = Random(181225)
    bins = Counter()
    hops = dev = 0
    for k in range(4):
        for tag in (I, OMEGA, ap(I, K), ap(I, ap(I, OMEGA))):
            tags, _ = walk(tag, lambda _: None, cap=8)
            u = label(k, tag, elem)
            t = ap(u, "s")
            assert reach(t, exposed(u, elem), k+4) == k+3
            cases, _ = walk(t, lambda w: inspect(w, k, tags, bins), bound=2, cap=10000)
            bins["starts"] += len(cases)
            # Force the dead x to supply the operator of the surrounding application.
            w = exposed(u, elem)
            q = (0, 0, 1, 1)
            for _ in range(k+4):
                w = replace(w, q, head(follow(w, q)))
            assert islam(follow(w, q))
            inspect(w, k, tags, bins)
            for j in range(4):
                w = t
                for d in range(14):
                    if j == 0 and d < k+6:
                        w = head(w) if isapp(w) else complete(w)
                    elif (j+d) % 6 == 0:
                        w = complete(w)
                        dev += 1
                    else:
                        w = sample(w, rng)
                    hops += 1
                    inspect(w, k, tags, bins)
                    if counts(w) > 2500:
                        break
            steps.cache_clear()
    assert all(bins[z] for z in ("dead_crossing", "two_live", "erased", "proper_checks", "spine_0", "spine_6")), bins
    return dict(seed=181225, trace_steps=hops, scheduled_developments=dev,
                positions=dict(sorted(bins.items())))


def pair(x, y):
    return lam("p", ap("p", x, y))


def frame(u, v):
    return ap(Q, swap(ap(J, pair(*u)), ap(J, pair(*v))))


def on(x):
    return tuple(ap(x, s) for s in states)


G = lam("d s a", frame(on(ap("d", "d")), on(ap("d", "d"))))
B = ap(G, G)


def example(x, y):
    return frame((x, y), on(B))


def open_positions(t, expected):
    # Screen possible Y(v_i) roots. Stop at already checked B(v_i) fields.
    candidates = []
    for u in expected:
        assert not free(insert(u, {"a": I, "s": I}))
    def search(u):
        if u in expected:
            candidates.append(u)
            return {expected.index(u)}
        if not isinstance(u, tuple):
            assert u != "s"
            return set()
        found = set().union(*(search(v) for v in u))
        if len(found) == 1:
            # A prefix with only one state has to involve some exterior name.
            # Do not abstract a new binder here. It could close a dangling index.
            state = states[next(iter(found))]
            parent = under(u, state, "s")
            assert free(specialize(parent, I))
        return found
    assert search(t) == {0, 1}
    return candidates


def leaf_test():
    # At a mixed leaf an unedited field persists through all splitting.
    # Exhaust all masks on a fixed finite set of differently shaped trees.
    # Check in addition that every actual one-step successor contains each label.
    graph, _ = walk(ap(J, "z"), lambda _: None, bound=5, cap=5000)
    tests = successes = moves = preserved = max_leaves = 0
    for t in graph:
        slots = [addr for addr, _ in tree(t)]
        max_leaves = max(max_leaves, len(slots))
        for bits in product((False, True), repeat=2*len(slots)):
            u = t
            labels = []
            for i, a in enumerate(slots):
                ys = tuple(("x" if b else "b")+str(k) for k, b in enumerate(bits[2*i:2*i+2]))
                labels.append(pair(*ys))
                u = replace(u, a, labels[-1])
            desired = pair("x0", "x1")
            ok = all(label == desired for _, label in tree(u))
            assert ok == all(bits)
            tests += 1
            successes += int(ok)
            for w in steps(u):
                more = [label for _, label in tree(w)]
                assert set(more) == set(labels)
                assert all(label == desired for label in more) == ok
                moves += 1
                preserved += int(not ok)
    assert successes == len(graph)
    return dict(shapes=len(graph), contractions=5, max_leaves=max_leaves, masks=tests,
                all_fields=successes, moves=moves, still_missing=preserved)


def control():
    u = ap(B, "s")
    r = exposed(B, example)
    assert reach(u, r, 2) == 2
    f = lam("x s a", example(*on("x")))
    assert reach(ap(f, B, "s"), r, 2) == 2
    for t in (I, K, OMEGA, ap(I, OMEGA)):
        x = label(2, t, example)
        assert reach(ap(x, "s"), exposed(x, example), 5) == 5
        assert reach(ap(f, x, "s"), exposed(x, example), 2) == 2
    # One alternate opening of the two *whole* fields.
    base = tuple(on(B))
    plain = ("x0", "x1")
    assert reach(frame(base, plain)[1], frame(plain, base)[1], 11) == 11
    earlier = tuple(specialize(r, v) for v in states)
    protected_checks = sum(blocker(view(w, "b")) for w in earlier)
    covers = 0
    rg, edges = walk(swap("X", "Y"), lambda _: None, cap=80)
    for t in rg:
        assert len(paths(t, "X")) == len(paths(t, "Y")) == 1
        assert head(t) in rg
        for depth in (0, 1, 2):
            back = ap(J, pair(*earlier))
            for _ in range(depth):
                back = ap(back, back)
            m = ap(Q, insert(t, {"X": ap(J, pair(*plain)), "Y": back}))
            roots = open_positions(m, earlier)
            assert all(roots.count(w) == 2**depth for w in earlier)
            covers += len(roots)
    return dict(half_delay=2, label_tests=4, old_child_rounds=2, first_charge=3,
                transposition_steps=11, swap_terms=len(rg), edges=edges,
                layers_tested=[0, 1, 2], shield_checks=protected_checks,
                eligible_roots=covers, masks=leaf_test())


if __name__ == "__main__":
    print(json.dumps(dict(substitution=state_test(), pending=delays(), control=control()),
                     indent=2, sort_keys=True))
