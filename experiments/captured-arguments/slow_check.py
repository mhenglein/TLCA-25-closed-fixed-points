"""Check the rotating driver, a replay with pruning, and infinitely many readings."""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from random import Random

from background_check import (I, OMEGA, ap, complete, counts, head, isapp, islam,
                              lam, paths, reach, steps, walk)
from carried_check import K, blocker, specialize, spine, terms, unspecialize, view
from refined_check import sample
from sites_check import free, insert, parallel
from zeros_check import follow, replace


def head_steps(t, n):
    for _ in range(n):
        t = head(t)
        assert t is not None
    return t


# These two do not end in s at both roots.
words = (ap("a", ap("s", "a")), ap("a", ap("a", "s")),
         ap("s", lam("b", ap("b", "a", "s"))), ap("a", lam("b", ap("s", "b", "a"))))


def decoding():
    images = set()
    nr = total = 0
    for n in range(1, 8):
        for t in terms(n):
            if not paths(t, "s"):
                continue
            total += 1
            for v in words:
                u = specialize(t, v)
                assert u not in images
                images.add(u)
                assert counts(u) > counts(t)
                assert unspecialize(u, v) == t
                assert parallel(u) == {specialize(w, v) for w in parallel(t)}
                nr += len(parallel(u))
    return dict(templates=total, images=len(images), parallel_targets=nr)


def tag(p, i, t):
    names = ["c"+str(j) for j in range(p)]
    return lam(" ".join(names), ap(names[i % p], t))


def next_tag(p):
    branches = [lam("t", tag(p, i+1, "t")) for i in range(p)]
    return lam("y", ap("y", *branches))


def index(p, t):
    probe = ap(t, *(lam("t", str(j)) for j in range(p)))
    for _ in range(300):
        if isinstance(probe, str):
            return int(probe)
        probe = head(probe)
        assert probe is not None
    raise AssertionError("label did not select a branch")


def layer(x, y):
    # The extra use of x is dead and can cross an application.
    return lam("w", ap("w", x, y, ap(K, I, ap(x, I))))


def rotating(k, h, t, outer=layer, updates=words[:2]):
    u = ap("d", *([I]*k), "d", ap(h, "r"))
    names = " ".join(["u"+str(i) for i in range(k)] + ["d", "r", "s", "a"])
    d = lam(names, outer(*(ap(u, v) for v in updates)))
    return ap(d, *([I]*k), d, t)


def exposed(u, outer=layer, updates=words[:2]):
    return lam("a", outer(*(ap(u, v) for v in updates)))


def inspect(t, p, i, k, bins):
    h, xs = spine(t)
    assert islam(h) and len(xs) <= k+3 and paths(t, "s")
    assert not free(specialize(t, I))
    bins["length_"+str(len(xs))] += 1
    if xs:
        assert xs[-1] == "s" and not free(t[0])
        if len(xs) >= 2:
            assert index(p, xs[-2]) == i
        if len(xs) >= 3:
            assert xs[:-3] == [I]*(len(xs)-3)
            return
        if len(xs) == 2:
            # Specialize an already reduced body. The actual term can still bind r.
            h = view(h, xs[-2])
            bins["specializations"] += 1
        h = view(h, "s")
    body = view(view(h, "a"), "w")
    bins["shielded"] += blocker(view(h, "b"))
    fn, fields = spine(body)
    assert fn == "w" and len(fields) == 3
    for x, v in zip(fields[:2], words[:2]):
        g = unspecialize(x, v)
        assert counts(g) < counts(x)
        inspect(g, p, (i+1) % p, k, bins)


def cycles():
    bins = Counter()
    rng = Random(181226)
    for p in range(1, 5):
        h = next_tag(p)
        for k, payload, i in product((0, 2), (I, ap(I, OMEGA)), range(p)):
            label = tag(p, i, payload)
            assert index(p, ap(h, label)) == (i+1) % p
            raw = ap(rotating(k, h, label), "s")
            aim = exposed(rotating(k, h, ap(h, label)))
            assert reach(raw, aim, k+3) == k+3
            bins["equations"] += 1
            seen, _ = walk(raw, lambda w: inspect(w, p, i, k, bins), bound=2, cap=5000)
            bins["starts"] += len(seen)
            # Work under r after consuming d but before consuming r.
            z = head_steps(raw, k+1)
            for _ in range(2):
                z = (complete(z[0][0]), z[0][1]), z[1]
                inspect(z, p, i, k, bins)
                bins["under_r"] += 1
            for j in range(3):
                z = raw
                for n in range(11):
                    if j == 0 and isapp(z):
                        z = head(z)
                    elif (j+n) % 4 == 0:
                        z = complete(z)
                    else:
                        z = sample(z, rng)
                    bins["sampled"] += 1
                    inspect(z, p, i, k, bins)
                    if counts(z) > 4500:
                        break
            steps.cache_clear()
    assert all(bins["length_"+str(i)] for i in range(6))
    return dict(seed=181226, checks=dict(sorted(bins.items())))


# Homogeneous two-ended list. The only reducing parts of the skeleton at
# completely expanded levels begin with P P or Q P.
P = lam("p q z w v", ap("p", "p", "q", "z", "z",
                        ap("p", "p", "q", "z", "w", ap("q", "p", "q", "z"), "v")))
Q = lam("p q z", ap("p", "p", "q", "z", "z", ap("q", "p", "q", "z"),
                     ap("q", "p", "q", "z")))


def G(z):
    return ap(Q, P, Q, z)


def H(z, w, t):
    return ap(P, P, Q, z, w, t)


def leaf(z, w):
    return H(z, w, G(z))


v = ap("a", "s")
z0 = ap("c", ap("d", "d", v))
g = lam("d s a c", leaf(z0, z0))
B = ap(g, g)
Z = ap("c", ap(B, v))
R1 = lam("a c", leaf(Z, Z))
V1 = specialize(R1, v)
Z1 = ap("c", V1)
R2 = lam("a c", leaf(Z1, Z1))


def E(x):
    return lam("c", leaf(Z, ap("c", x)))


def holding():
    # Two copies stay held. On the third, catch up both postponed steps
    # under a binder, allow the live boundary to fail there and then erase it.
    arg = ap(B, v)
    body = lam("y b", ap("b", "y", "y", ap(K, I, ap("y", I))))
    usual = head(ap(body, head_steps(arg, 2)))
    held = head(ap(body, arg))
    site = (0, 1, 1, 0)
    for _ in range(2):
        changed = replace(held, site, head(follow(held, site)))
        assert changed in steps(held)
        held = changed
    assert follow(held, site) == V1
    for path in ((0, 1, 1), (0, 1), (0, 1)):
        prev = held
        held = replace(held, path, head(follow(held, path)))
        assert held in steps(prev)
        usual = replace(usual, path, head(follow(usual, path)))
    assert held == lam("b", ap("b", arg, arg, I))
    assert held != usual
    for path in ((0, 0, 1), (0, 0, 0, 1)):
        held = replace(held, path, head_steps(follow(held, path), 2))
    assert held == usual
    steps.cache_clear()
    return dict(replayed_on_dead=2, held=2, crossing_steps=1, erased=True)


@lru_cache(maxsize=8)
def branch(z, w, move):
    x = leaf(z, w)
    if move == 0:  # Back and then front.
        x = (x[0], head_steps(x[1], 3))
        x = head_steps(x, 5)
    else:          # Front twice.
        x = head_steps(x, 10)
    sites = ((1, 0), (1, 1, 0))
    ref = [leaf(z, z), leaf(z, z)]
    ref[move] = leaf(z, w)
    assert x == H(z, z, ap(ref[0], ap(ref[1], G(z))))
    return x, sites


@lru_cache(maxsize=512)
def spread(z, w, road):
    if not road:
        return leaf(z, w), [(0, 1)]
    outer, sites = branch(z, w, road[0])
    fields = []
    for i, path in enumerate(sites):
        value = w if i == road[0] else z
        assert follow(outer, path) == leaf(z, value)
        out, new = spread(z, value, road[1:])
        outer = replace(outer, path, out)
        fields += [path+a for a in new]
    return outer, fields


def alternatives():
    result = []
    for depth in range(7):
        base, fields = spread("z", "z", (0,)*depth)
        assert len(set(fields)) == len(fields) == 2**depth
        for i, road in enumerate(product((0, 1), repeat=depth)):
            edited, same = spread("z", "x", road)
            assert same == fields
            assert edited == replace(base, fields[i], "x")
            assert insert(edited, {"x": "z"}) == base
        assert all(follow(base, pos) == "z" for pos in fields)
        result.append(dict(depth=depth, sites=len(fields), alternatives=len(fields)-1,
                           rounds_at_most=10*depth, skeleton_nodes=counts(base)))
    return result


def wave(t):
    # Symbolic field names have no redexes.
    if t == G("z"):
        return head_steps(t, 3)
    if t in (leaf("z", "w"), leaf("z", "z")) or (
            isapp(t) and t[0] in (leaf("z", "w")[0], leaf("z", "z")[0])):
        old = wave(t[1])
        return head_steps((t[0], old), 5)
    assert isapp(t)
    return ap(wave(t[0]), wave(t[1]))


def homogeneous():
    assert not steps(P) and not steps(Q)
    assert head_steps(H("z", "w", "t"), 5) == H("z", "z", ap(leaf("z", "w"), "t"))
    assert head_steps(G("z"), 3) == ap(leaf("z", "z"), G("z"))
    t = leaf("z", "w")
    sizes = []
    for _ in range(6):
        assert len(paths(t, "w")) == 1 and head(t) is not None
        sizes.append(counts(t))
        t = wave(t)
    def skeleton(t):
        assert len(paths(t, "w")) == 1
        assert head(t) is not None
    rg, edges = walk(leaf("z", "w"), skeleton, bound=7, cap=10000)
    assert reach(ap(B, "s"), R1, 2) == 2
    f = lam("y s a", E(ap("y", v)))
    assert reach(ap(f, B, "s"), R1, 2) == 2
    # Exactly the three background fields. Two simultaneous root rounds.
    a = head(ap(B, v))
    t1 = leaf(ap("c", a), ap("c", a))
    assert t1 == insert(leaf("w", "w"), {"w": ap("c", a)})
    assert head(a) == V1 and lam("a c", insert(leaf("w", "w"), {"w": ap("c", head(a))})) == R2
    assert len(paths(leaf("w", "w"), "w")) == 3
    checked = blocker(view(V1, "b"))
    # Regard the prepared root as a letter at c's argument. Any larger subterm
    # carrying its s in isolation is open in c, except for the entire lambda.
    def scan(t):
        if not isinstance(t, tuple):
            return t == "s"
        if t == V1:
            return True
        parts = [scan(u) for u in t]
        if any(parts):
            assert paths(t, "c")
        return any(parts)
    for w in rg:
        assert scan(insert(w, {"z": Z1, "w": Z1}))
    # Test the rotating driver on the same list operator.
    h = next_tag(3)
    for i in range(3):
        lt = tag(3, i, OMEGA)
        u = rotating(2, h, lt, E, (v,))
        r = rotating(2, h, ap(h, lt), E, (v,))
        assert head_steps(ap(u, "s"), 5) == exposed(r, E, (v,))
    return dict(waves_nodes=sizes, depth=7, skeleton_states=len(rg), edges=edges,
                first_binder_check=checked, prepared_fields=3, old_cost=2, period_3_tests=3,
                simultaneous=alternatives())


if __name__ == "__main__":
    print(json.dumps(dict(words=decoding(), rotating=cycles(), replay=holding(),
                          list_control=homogeneous()), indent=2, sort_keys=True))
