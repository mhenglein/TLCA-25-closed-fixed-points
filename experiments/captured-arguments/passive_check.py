"""Finite lambda controls for passive openings of applied observations."""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
import json

from background_check import (I, OMEGA, ap, complete, head, isapp, islam, lam,
                              paths, shift, steps, swap, walk)
from nested_check import Q
from sites_check import free, insert, paint, phases
from zeros_check import follow, path, replace


K = lam("v w", "v")
D = lam("d h x", ap("d", "d", "h", "x", ap("h", I, ap("x", I))))
J = ap(D, D, K)
assert not steps(D) and head(head(head(ap(J, "x")))) == ap(J, "x", ap(K, I, ap("x", I)))


def N(u, v):
    return ap(Q, swap(ap(J, u), ap(J, v)))


def body(x, y):
    return lam("a", ap("a", x, y))


def seed(v):
    i = ap(v, I)
    s = ap(v, "s")
    return lam("s", body(N(i, i), N(s, s)))


G = lam("d", seed(ap("d", "d")))
B = ap(G, G)
C = ap(B, I)
F = lam("r s", body(N(ap("r", I), C), N(ap("r", "s"), ap(B, "s"))))
assert head(B) == head(ap(F, B)) == seed(B)
assert head(head(C)) == body(N(C, C), N(C, C))


def subterms(t):
    if isinstance(t, tuple):
        for u in t:
            yield u
            yield from subterms(u)


def pending():
    codes = [lam("h", t) for t in [I, K, ap("h", I, I), D]]
    total = prefixes = 0
    for q in codes:
        pool = [v for k in range(17) for v in phases(k, q)[:-1]]
        seen = set(pool)
        assert len(pool) == len(seen)
        total += len(pool)
        for v in pool:
            xs = set(subterms(v))
            assert not (seen & xs)
            r = v
            while isapp(r):
                r = r[0]
                if steps(r):
                    u = r
                    for _ in range(21):
                        if not steps(u):
                            break
                        assert len(steps(u)) == 1
                        u = head(u)
                    assert not steps(u)
                    prefixes += 1
    return dict(codes=len(codes), pending_forms=total, nonnormal_prefixes=prefixes)


def mask(t, x="x"):
    while isapp(t):
        t = t[0]
    return t == x


def compare(u, v, b):
    if isapp(u) and mask(u):
        return 1
    if u == "x":
        assert v == b
        return 0
    if isinstance(u, tuple):
        assert isinstance(v, tuple) and len(v) == len(u)
        return sum(compare(a, w, b) for a, w in zip(u, v, strict=True))
    assert u == v
    return 0


def damage_test():
    inputs = [I, K, ap(I, I), lam("x", ap("x", "x")), OMEGA, ap(I, K)]
    erased = lam("w", ap(ap(I, K), "w", ap("w", I)))
    contexts = [ap("x", I), ap(J, "x"), ap(erased, "x"),
                ap(ap(I, K), "x", ap("x", I)), ap(ap(I, I), ap("x", "x")),
                ap("x", lam("v", ap("v", "x")))]
    pool = (contexts + [lam("b", ap("b", s, t))
                        for s, t in product(contexts, repeat=2)])
    changed = restored = checks = exceptions = 0
    for u, b in product(pool, inputs):
        v = insert(u, {"x": b})
        broken = False
        for _ in range(8):
            num = compare(u, v, b)
            exceptions += num
            checks += 1
            mismatch = v != insert(u, {"x": b})
            if not num:
                assert not mismatch
                if broken and paths(u, "x"):
                    restored += 1
                    broken = False
            changed += int(mismatch)
            broken |= mismatch
            u, b, v = map(complete, (u, b, v))
    assert changed and restored
    return dict(histories=checks, nonliteral=changed, spines_seen=exceptions,
                exact_again_with_surviving_input=restored)


def spine(t):
    args = []
    while isapp(t):
        args.append(t[1])
        t = t[0]
    return t, list(reversed(args))


@lru_cache(maxsize=2000)
def absent(t):
    # A positive answer needs an actual repeated head state or one of the
    # two proved recurrences, never mere exhaustion of the search.
    seen = set()
    for _ in range(96):
        h, xs = spine(t)
        if (h == D and len(xs) >= 3 and xs[:2] == [D, K]) or (
                h == Q[0] and len(xs) >= 2 and xs[0] == Q[1]):
            return True
        if t in seen:
            return True
        seen.add(t)
        t = head(t)
        if t is None:
            return False
    raise AssertionError("head test unresolved")


def swap_test():
    seen, edges = walk(swap("X", "Y"), lambda _: None, cap=80)
    stats = Counter()
    for t in seen:
        assert absent(t) and islam_or_reaches(t[1])
        for u in subterms(t):
            v = u
            for _ in range(32):
                w = head(v)
                if w is None:
                    break
                v = w
            else:
                raise AssertionError("subterm head unresolved")
            h, _ = spine(v)
            if isinstance(h, int):
                stats["rigid"] += 1
            elif islam(h):
                stats["binder"] += 1
            else:
                assert u == h and h in ("X", "Y")
                stats["bare_site"] += 1
        for x in ("X", "Y"):
            word, = paths(t, x)
            assert "L" in word
    return sorted(seen, key=repr), dict(states=len(seen), edges=edges, proper=stats)


def islam_or_reaches(t):
    for _ in range(32):
        if islam(t):
            return True
        t = head(t)
        if t is None:
            return False
    return False


# Independent syntactic grammar for J. Before insertion of K, h can be bound.
@lru_cache(maxsize=2000)
def carrier(t, h):
    if t == ap(D, D, h):
        return True
    if islam(t):
        x, n = parse_j(t[0], shift(h, 1))
        assert x == 0 and n > 0
        return True
    if isapp(t) and islam(t[0]) and t[1] == h and islam(t[0][0]):
        x, n = parse_j(t[0][0][0], 1)
        assert x == 0 and n > 0
        return True
    return False


def parse_j(t, h=K):
    garbage = []
    while isapp(t) and not carrier(t[0], h):
        garbage.append(t[1])
        t = t[0]
    assert isapp(t)
    x = t[1]
    for v in garbage:
        if h != K:
            assert v == ap(h, I, ap(x, I))
        else:
            assert v == I or (isapp(v) and v[0] in (ap(K, I), head(ap(K, I))))
    return x, len(garbage)


def check_j():
    root = ap(J, "z")
    seen, _ = walk(root, lambda _: None, bound=8, cap=10000)
    edges = extras = maximum = 0
    exposed = []
    for t in seen:
        labels = []
        u = paint(t, labels)
        x, m = parse_j(u)
        assert x == labels[0]
        assert paths(u, x) == ["L"*m+"R"]
        maximum = max(maximum, len(labels))
        if len(labels) > 1:
            exposed.append(t)
        for v in steps(u):
            y, _ = parse_j(v)
            assert x == y
            extras += int(len(paths(v, y)) > 1)
            edges += 1
    assert exposed and extras
    return sorted(exposed, key=repr), dict(states=len(seen), moves=edges,
                                           with_copies=len(exposed), maximum=maximum,
                                           generating_copies=extras)


def holes(t, prefix=()):
    for i, u in enumerate(t):
        a = prefix+(i,)
        if absent(u):
            yield a
        elif isinstance(u, tuple):
            yield from holes(u, a)


def decode(t, n, a=()):
    if not n:
        yield a
        return
    if not islam(t) or not isapp(t[0]) or not isapp(t[0][0]) or t[0][0][0] != 0:
        return
    t = t[0][0][1]
    a += (0, 0, 1)
    while isapp(t) and absent(t[1]):
        a += (1,)
        t = t[1]
    if not isapp(t):
        return
    choices = list(holes(t))
    if len(choices) != 2:
        return
    for p in choices:
        w, b = follow(t, p), a+p
        while isapp(w) and absent(w[0]):
            w, b = w[0], b+(0,)
        if isapp(w):
            yield from decode(w[1], n-1, b+(1,))


def binary(n):
    def build(word):
        if not word:
            return "z", C
        u, v = build(word[1:])
        # Only the other side is expanded by the exact previous layer.
        ri = swap("X", "Y")
        if word[0]:
            for _ in range(11):
                ri = head(ri)
        branch = insert(ri, {"X": ap(J, u), "Y": ap(J, v)})
        return body(ap(Q, branch), N(C, C)), body(N(v, v), N(C, C))

    all_t = set()
    sites = set()
    for w in product((0, 1), repeat=n):
        u, v = build(w)
        assert insert(u, {"z": C}) == v
        all_t.add(v)
        sites.add(path(u, "z"))
    t, = all_t
    assert set(decode(t, n)) == sites and len(sites) == 2**n
    return len(sites)


def experiment(rs, js):
    rng = Random(170425)
    counts = Counter()

    def install(t, k):
        return ap(Q, t) if k == 0 else ap(Q, install(t, k-1))

    def destroy(t, depth):
        if t == ap("z", I):
            assert depth
            counts["replacements"] += 1
            return rng.choice([I, OMEGA, 0, depth-1, ap(depth-1, I)])
        if isinstance(t, tuple):
            return tuple(destroy(x, depth+islam(t)) for x in t)
        return t

    for i, r in enumerate(rs):
        for n in (1, 2, 3):
            u = "z"
            for j in range(n):
                w = r if j == 0 else rng.choice(rs)
                op = rng.choice(js) if j == 0 else ap(J, "z")
                inner = insert(op, {"z": u})
                v = insert(w, {"X": inner, "Y": ap(J, C)})
                u = body(install(v, rng.randrange(5)), N(C, C))
            for item in (u, complete(u)):
                broken = destroy(item, 0)
                assert len(paths(broken, "z")) == 1
                answer = path(broken, "z")
                filled = insert(broken, {"z": C})
                assert not free(filled)
                found = list(decode(filled, n))
                assert answer in found and len(found) <= 2**n
                counts["endpoints"] += 1
                counts["returned"] += len(found)
                counts["altered"] += int(broken != item)
    return counts


if __name__ == "__main__":
    rset, rstats = swap_test()
    jset, jstats = check_j()
    data = dict(heads=rstats, garbage=jstats, drivers=pending(),
                development=damage_test(), decoder=experiment(rset, jset),
                binary=[binary(i) for i in range(6)])
    print(json.dumps(data, sort_keys=True, indent=2))
