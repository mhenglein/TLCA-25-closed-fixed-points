"""Check guarded delays, charges, and nested readings on concrete lambda terms."""
from functools import lru_cache
from itertools import product
import json

from background_check import (DELTA, I, OMEGA, ap, complete, counts, head, inst,
                              isapp, islam, lam, paths, reach, steps, walk)


def start(k, q):
    dummies = " ".join("u"+str(i) for i in range(k))
    args = [I]*k
    p = lam(dummies+" s h", ap("h", q, I, ap("h", "s", *args, "s", "h")))
    return ap(I, p, *args, p, I)


def free(t, depth=0):
    if isinstance(t, int):
        return t >= depth
    if isinstance(t, str):
        return True
    return any(free(v, depth+islam(t)) for v in t)


def normal_or_binder(t, limit):
    # No normal form needed. Try to expose one outer lambda for closed parts.
    if not free(t):
        u = t
        for _ in range(limit):
            if islam(u):
                break
            u = head(u)
            assert u is not None
        assert islam(u)
    if isinstance(t, tuple):
        for c in t:
            normal_or_binder(c, limit)


def phases(k, q):
    w = start(k, q)
    u, ps = w, []
    assert not steps(q) and not free(w)
    for _ in range(k+3):
        assert isapp(u)
        for c in u:
            normal_or_binder(c, k+8)
        assert steps(u) == (head(u),) and complete(u) == head(u)
        ps.append(u)
        u = head(u)
    assert u == ap(I, q, I, w) and len(set(ps)) == k+3
    return ps+[u]


@lru_cache(maxsize=5000)
def parallel(t):
    if not isinstance(t, tuple):
        return frozenset([t])
    if islam(t):
        return frozenset((v,) for v in parallel(t[0]))
    l, r = t
    both = product(parallel(l), parallel(r))
    ordinary = set(both)
    contracted = {inst(a[0], b) for a, b in ordinary} if islam(l) else set()
    return frozenset(ordinary | contracted)


def paint(t, labels):
    if t == "z":
        y = "z"+str(len(labels))
        labels.append(y)
        return y
    if isinstance(t, tuple):
        return tuple(paint(x, labels) for x in t)
    return t


def insert(t, env):
    if isinstance(t, tuple):
        return tuple(insert(x, env) for x in t)
    return env.get(t, t)


def check_case(q):
    s = ap(I, q, I, "z")
    def has_input(t):
        assert head(t) is not None and paths(t, "z")
    graph, edges = walk(s, has_input)
    nums = [len(paths(t, "z")) for t in graph]
    assert max(nums) <= 3
    stops = {k: phases(k, q) for k in (0, 1, 4, 11, 35)}
    pending = [t for ps in stops.values() for t in ps[:-1]]
    assert len(pending) == len(set(pending))
    # The last forced step witnesses the upper price. Its predecessors
    # have no proper closed zero, checked above even under binders.
    for k, ps in stops.items():
        assert ps[-1] == insert(s, {"z": ps[0]})
        assert all(parallel(a) == {a, b} for a, b in zip(ps, ps[1:]))
        assert reach(ps[0], ps[-1], k+3) == k+3

    trials = moves = selfloops = copies = erasures = 0
    for t in graph:
        labels = []
        u = paint(t, labels)
        open_rounds = parallel(u)
        for v in open_rounds:
            for y in labels:
                n = len(paths(v, y))
                copies += int(n > 1)
                erasures += int(n == 0)
        for k in (0, 1, 4):
            ps = stops[k]
            for ix in product(sorted({0, 1, k+2}), repeat=len(labels)):
                env = dict(zip(labels, (ps[i] for i in ix)))
                x = insert(u, env)
                # One free head step. No traversal of an active driver.
                assert head(x) == insert(head(u), env)
                # Independent computation, first by full parallel reduction
                # on the closed term, then by one tick per original hole
                # together with parallel reduction of the open exterior.
                actual = parallel(x)
                expected = {insert(v, dict(zip(labels, choices)))
                            for v in open_rounds
                            for choices in product(*[ps[i:i+2] for i in ix])}
                assert actual == expected and complete(x) in actual
                trials += 1
                moves += len(actual)
                selfloops += int(x in actual)
    return dict(open_terms=len(graph), edges=edges,
                multiplicities=sorted(set(nums)), phases_checked=len(pending),
                terms_tested=trials, distinct_round_targets_summed=moves,
                reflexive=selfloops, copied_labels=copies, erased_labels=erasures)


def tower():
    d = lam("s n z", ap("s", "s", "n", ap("s", "s", "n", "z")))
    f = ap(d, d, I)
    # A is opaque here. The grammar proof licenses every closed fixed zero.
    assert reach(ap(f, "z"), ap(f, ap(f, "z")), 3) == 3
    n = 9
    raw, transparent = "A", "A"
    for _ in range(n):
        raw, transparent = ap(f, raw), ap(I, transparent)
    test = ap(f, transparent)
    for j in range(n):
        assert head(test[1]) is not None
        test = ap(f, head(test[1]))
    assert test == ap(f, "A")
    readings = []
    for i in range(1, n+1):
        u = "z"
        for _ in range(i):
            u = ap(f, u)
        assert paths(u, "z") == ["R"*i]
        readings.append(len(paths(u, "z")[0]))
    assert paths(raw, "A") == ["R"*n]
    return dict(nested_word_lengths=readings, transparent_contractions=n)


if __name__ == "__main__":
    kl = lam("a b", "a")
    dup = lam("a", ap("a", "a"))
    op = ap("h", DELTA, DELTA)
    tests = {
        "single": ap(op, "x"),
        "two": ap(op, "x", "x"),
        "under_binder": ap(op, lam("b", ap("b", "x", ap("b", "x")))),
        "discard": ap(op, ap("h", kl, "x", "x")),
        "copy": ap(op, ap("h", dup, "x")),
        "both": ap(op, ap("h", kl, ap("h", dup, "x"), "x")),
        "nested": ap(op, lam("b", ap("h", lam("j", ap("b", "j", "j")), "x"))),
    }
    stats = {name: check_case(lam("h x", v)) for name, v in tests.items()}
    assert sum(x["erased_labels"] for x in stats.values()) > 0
    assert sum(x["copied_labels"] for x in stats.values()) > 0
    print(json.dumps(dict(cases=stats, controls=tower()), indent=2, sort_keys=True))
