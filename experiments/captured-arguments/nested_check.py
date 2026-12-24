"""Single surviving input after a parallel round. Two choices under a neutral prefix."""
from functools import lru_cache
from itertools import product
import json

from background_check import (DELTA, I, OMEGA, ap, head, islam, isapp, lam, paths,
                              reach, steps, swap, walk)
from sites_check import free, insert, paint, parallel, phases
from zeros_check import path, follow, replace


def bury(v):
    return ap(lam("h", ap("h", I)), lam("b", v))


def erase_many(v):
    body = ap(lam("u", "w"), lam("c", ap("w", "c", "w")))
    return ap(lam("w", body), v)


def tests(v):
    return (v, bury(v), erase_many(v), erase_many(bury(v)), bury(erase_many(v)),
            ap(lam("w", ap(lam("u", bury("w")), ap("w", "w"))), v))


def shell(pos, x):
    return ap(OMEGA, x) if pos else x


@lru_cache(maxsize=512)
def live(t, pos):
    # Inspect each occurrence individually in the entire graph after renaming.
    labels = []
    u = paint(t, labels)
    assert labels
    graph, _ = walk(u, lambda _: None, cap=300)
    keep = [x for x in labels if all(paths(v, x) for v in graph)]
    assert len(keep) == 1 and shell(pos, keep[0]) in graph
    for x in labels:
        if x != keep[0]:
            assert not paths(shell(pos, keep[0]), x)
    return u, tuple(labels), keep[0]


def residuals():
    # At release I Q I w converts to Omega w. Until then the filling is atomic.
    code = lam("h", ap("h", DELTA, DELTA))
    gs = ap(I, code, I, "z")
    assert not free(code) and reach(gs, shell(True, "z"), 8) == 3
    cases = compared = retained = copied = erased = dead = under = 0
    pool = [p for k in (0, 1, 4, 13) for p in [phases(k, code)]]
    for pos in (False, True):
        for v in tests("z"):
            c = shell(pos, v)
            assert len(paths(c, "z")) == 1
            projected = parallel(c)
            for t in projected:
                u, names, keep = live(t, pos)
                copied += int(len(names) > 1)
                dead += len(names)-1
                under += int(len(path(u, keep)) > len(paths(u, keep)[0]))
                # Inspect every subsequent contraction at these named positions.
                erased += sum(not paths(w, x) for w in steps(u) for x in names)
            for ps in pool:
                for i, w in enumerate(ps[:-1]):
                    expected = set()
                    for t, wp in product(projected, (w, ps[i+1])):
                        u, names, keep = live(t, pos)
                        actual = insert(t, {"z": wp})
                        restored = insert(u, {x: wp for x in names if x != keep})
                        assert len(paths(restored, keep)) == 1
                        assert insert(restored, {keep: wp}) == actual
                        # Follow a root-to-input address through the restored value.
                        a = path(u, keep)
                        assert follow(actual, a) == wp
                        assert replace(actual, a, keep) == restored
                        expected.add(actual)
                        retained += 1
                    source = insert(c, {"z": w})
                    observed = parallel(source)
                    assert observed == expected
                    compared += len(observed)
                    cases += 1
    assert copied and erased and under and dead
    return dict(wrappers=2*len(tests("z")), phases=sum(len(ps)-1 for ps in pool),
                cases=cases, distinct_round_targets_summed=compared,
                selections=retained, copied_open_results=copied, dead_occurrences=dead,
                missing_names_after_contraction_summed=erased, live_under_binder=under)

D = lam("s z", ap("s", "s", ap("s", "s", "z")))
Q = ap(D, D)


def node(x, y):
    return ap(Q, swap(ap(Q, x), ap(Q, y)))


G = lam("d", node(ap("d", "d"), ap("d", "d")))
A = ap(G, G)
E = lam("z", node("z", A))
assert head(A) == node(A, A)
assert reach(ap(Q, "z"), ap(Q, ap(Q, "z")), 2) == 2


def links(t, tip):
    # Each operator is Q or an abstraction closing a nonempty chain.
    count = 0
    while t != tip:
        assert isapp(t)
        l, t = t
        if l != Q:
            assert islam(l) and links(l[0], 0) >= 1
        count += 1
    return count


def unary():
    root = ap(Q, "z")
    values, _ = walk(root, lambda _: None, bound=7, cap=20000)
    nxt = set()
    moves = 0
    for t in values:
        for v in steps(t):
            moves += 1
            nxt.add(v)
    for v in values | nxt:
        i = links(v, "z")
        assert paths(v, "z") == ["R"*i]
    states, _ = walk(swap("X", "Y"), lambda _: None, cap=80)
    for v in states:
        assert all(len(paths(v, x)) == 1 and "L" in paths(v, x)[0] for x in ("X", "Y"))
    return dict(swap_states_avoiding_rightmost=len(states),
                through_seven=len(values), edges_from_there=moves,
                through_eight=len(values | nxt),
                links=sorted({links(t, "z") for t in values | nxt}))


# Find raw maximal proper closed zeros without using the known construction
# addresses. The inputs here have terminating or looping weak head computations
# except Q and A. Use only recognized recurrences or already proved zeros.
@lru_cache(maxsize=2048)
def zero(t):
    if free(t):
        return False
    seen = set()
    for _ in range(48):
        if islam(t):
            return False
        if t in seen or t == A or (isapp(t) and t[0] == Q):
            return True
        seen.add(t)
        t = head(t)
        assert t is not None
    raise AssertionError("unresolved zero test")


@lru_cache(maxsize=2048)
def holes(t):
    def visit(v, address):
        if zero(v):
            yield address
        elif isinstance(v, tuple):
            for j, w in enumerate(v):
                yield from visit(w, address+(j,))
    return tuple(p for j, w in enumerate(t) for p in visit(w, (j,)))


def locate(t, n, b):
    # Branch n times at two-hole nodes, traversing any one-hole nodes.
    if n == 0 and t == b:
        yield ()
        return
    h = holes(t)
    if len(h) == 1 or (len(h) == 2 and n > 0):
        for a in h:
            for rest in locate(follow(t, a), n-(len(h) == 2), b):
                yield a+rest


def choose(word, extra):
    # Start at E^n(z), expand extra leading Q links and transpose when going right.
    if not word:
        return "z", A
    u, v = choose(word[1:], extra)
    raw = head(ap(E, u))
    assert raw == node(u, A)
    k = extra+1
    wrapped = raw
    for _ in range(extra):
        wrapped = head(head(wrapped))
    assert paths(wrapped, "z")[0].startswith("R"*k)
    where = (1,)*k
    space = follow(wrapped, where)
    assert space == swap(ap(Q, u), ap(Q, A))
    if word[0]:
        for _ in range(11):
            space = head(space)
        assert space == swap(ap(Q, A), ap(Q, u))
    p = path(swap("L", "R"), "L" if word[0] else "R")+(1,)
    assert follow(space, p) == A
    space = replace(space, p, v)
    opened = replace(wrapped, where, space)
    full = head(A)
    for _ in range(extra):
        full = head(head(full))
    assert follow(full, where) == swap(ap(Q, A), ap(Q, A))
    full = replace(full, where, swap(ap(Q, v), ap(Q, v)))
    assert insert(opened, {"z": A}) == full
    return opened, full


def binary(n, extra):
    values = set()
    found = set()
    for word in product((0, 1), repeat=n):
        u, v = choose(word, extra)
        values.add(v)
        loc = path(u, "z")
        assert len(paths(u, "z")) == 1 and follow(v, loc) == A
        found.add(loc)
    assert len(values) == 1
    actual, = values
    decoded = set(locate(actual, n, A))
    assert decoded == found and len(decoded) == 2**n
    return dict(n=n, extra=extra, choices=len(decoded))


if __name__ == "__main__":
    print(json.dumps(dict(residuals=residuals(), unary=unary(),
                          levels=[binary(n, k) for k in (0, 3, 9) for n in range(6)]),
                     sort_keys=True, indent=2))
