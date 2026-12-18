"""Finite falsification tests for the common-value construction. Python 3.12."""
from collections import Counter
from itertools import product
import json

from background_check import OMEGA, I, ap, complete, head, inst, isapp, islam, lam, steps
from late_check import encoded
from sites_check import free


def pair(x, y):
    return lam("z", ap("z", x, y))


def select(j, n):
    names = ["e" + str(i) for i in range(n)]
    return lam(" ".join(names), names[j])


def first_binder(t):
    for i in range(800):
        if islam(t):
            return t, i
        t = head(t)
        assert isapp(t) or islam(t)
    raise AssertionError("weak head budget exhausted")


# Use Scott numerals with zero exit first, as in Stopping printers.
ZERO = lam("z s", "z")


def succ(v):
    return lam("z s", ap("s", v))


def num(n):
    v = ZERO
    for _ in range(n):
        v = succ(v)
    return v


HALF = lam("r u", ap("u", ap("r", "r", "u")))
THETA = ap(HALF, HALF)


def loop(n, initial, update, cont):
    body = lam("r n t k", ap("n", ap("k", "t"),
                              lam("a", ap("r", "a", update("t"), "k"))))
    return ap(THETA, body, ap(I, num(n)), initial, cont)


def acc(n, cont):
    return loop(n, ZERO, succ, cont)


def dispatch():
    c = Counter()
    for e, k, x, m in product(range(2), range(2, 4), range(4, 7), range(8)):
        # I in the role of the interpreter. Any early reduction changes a literal code.
        a = ap(I, "e")
        w = ap(I, "w")
        v = ap(I, "v")
        rev = loop(m, v, lambda t: ap(a, pair(w, t)), lam("q", pair(w, "q")))
        t = acc(e, lam("e", acc(k, lam("w", acc(x, lam("v", rev))))))
        assert not free(t)
        actual, h = first_binder(t)
        key = ap(I, num(k))
        target = ap(I, num(x))
        for _ in range(m):
            target = ap(ap(I, num(e)), pair(key, target))
        assert actual == pair(key, target)
        c["stacks"] += 1
        c["max_steps"] = max(c["max_steps"], h)
    for k, p in product(range(4), range(4)):
        end = pair(ap(I, "w"), ap(I, "p"))
        t = acc(k, lam("w", acc(p, lam("p", end))))
        actual, _ = first_binder(t)
        assert actual == pair(ap(I, num(k)), ap(I, num(p)))
        c["anchors"] += 1
    return c


def update(t, period, inc):
    if not inc:
        return t
    args = [select((j+inc) % period, period) for j in range(period)]
    return ap(t, lam("b y", pair(ap("b", *args), "y")))


def sample_layer(u, v):
    # Nontrivial fields and an outer binder, with no list semantics assumed.
    return lam("a", ap("a", pair(u, v), OMEGA))


def driver():
    c = Counter()
    r = 3
    xs = ["x" + str(i) for i in range(r)]
    rows = [sample_layer(xs[0], xs[0]), sample_layer(xs[1], xs[2]),
            sample_layer(xs[2], xs[0])]
    code = encoded(lam("j " + " ".join(xs), ap("j", *rows)))
    for h, period in product((1, 2, 4), (1, 2, 3)):
        children = [ap("r", *([I]*h), "r", "d", select(j, r),
                       update("t", period, j)) for j in range(r)]
        body = lam("r d j t a", ap("d", I, "j", *children, "a"))
        seed = body
        for _ in range(h):
            seed = (seed,)
        assert not steps(seed) and not steps(code)
        for i in range(r):
            half = ap(seed, *([I]*h), seed, code, select(i, r))
            for t in (ap(I, "t"), OMEGA):
                x = ap(half, t)
                for n in range(h+4):
                    assert isapp(x) and x[1] == t
                    if n < h:
                        c["paid_spines"] += 1
                        assert len(steps(x)) == len(steps(t)) + 1
                    x = head(x)
                args = [ap(seed, *([I]*h), seed, code, select(j, r),
                           update(t, period, j)) for j in range(r)]
                assert x == lam("a", ap(code, I, select(i, r), *args, "a"))
                # Unfold just the open decoder to check the row selection.
                # Place private arguments, restore them only at the end.
                # Complete the guarded code first. The mock layer has only
                # self-steps below its payload, so contracting them is harmless.
                plain = complete(inst(code[0], I))
                y = ap(plain, select(i, r), *xs, "a")
                for _ in range(1+r+r+1):
                    y = head(y)
                assert lam("a", y) == rows[i]
                c["first_binders"] += 1
        for b, j in product(range(period), range(r)):
            x = update(pair(select(b, period), "tag"), period, j)
            target = pair(select((b+j) % period, period), "tag")
            for _ in range(8):
                if x == target:
                    break
                x = complete(x)
            assert x == target
            c["rotations"] += 1
    return c


# Constants stand for p, two distinct enabled keys, and a failed key.
P, ZERO_KEY, ONE_KEY, FAILED = -1, -2, -3, -4
ENABLED = (P, ZERO_KEY, ONE_KEY)


def on(x, live):
    return x != P if x < 0 else x in live


def good(rows, live):
    if any((i in live) != on(r, live) for i, (_, r) in enumerate(rows)):
        return False
    # For each possible enabled key, look for a nonempty closed right path.
    for k in ENABLED:
        active = {i for i in live if
                  (rows[i][0] if on(rows[i][0], live) else P) == k}
        for i in active:
            j = i
            for _ in range(len(active)):
                j = rows[j][1]
                if j not in active:
                    break
                if j == i:
                    return False
    return True


def prune(rows):
    live = set(range(len(rows)))
    while True:
        keep = set()
        for i in live:
            path, j = [], i
            while j in live and j not in path:
                path.append(j)
                j = rows[j][1]
            if j < 0 and j != P:
                keep.add(i)
            elif j in live:
                keys = {rows[v][0] for v in path[path.index(j):]}
                if any(k in live or k == FAILED for k in keys):
                    keep.add(i)
                elif len({x if x < 0 else P for x in keys}) > 1:
                    keep.add(i)
        if keep == live:
            return live
        live = keep


def verify(rows, masks, c, edges):
    live = prune(rows)
    ok = [u for u in masks if good(rows, u)]
    assert live in ok and all(u <= live for u in ok)
    c["systems"] += 1
    c["multiple_markings"] += len(ok) > 1
    c["admissible"] += len(ok)
    # A link issued at a large level can follow only constant stretches.
    for k in ENABLED:
        same = {}
        for i in live:
            a, b = rows[i]
            if a not in live and (a if a < 0 else P) == k:
                same[i] = b
        rank = {}
        for i in live:
            j, r = i, 0
            while j in same:
                j = same[j]
                r += 1
                assert r <= len(rows)
            rank[i] = r
        for i, j in same.items():
            assert rank[i] > rank.get(j, 0)
            edges.add((rank[i], rank.get(j, 0)))
            c["paid_edges"] += 1
    # Keep vertices with arbitrarily long paths on the marked graph.
    core = live
    for _ in range(len(rows)):
        core = {i for i in core if any(j in core for j in rows[i])}
    c["cyclic" if core else "acyclic"] += 1
    # Ambiguity of supports must force a cycle.
    if len(ok) > 1:
        assert core


def graphs():
    summary, edges = [], set()
    for n in (1, 2, 3):
        c = Counter()
        masks = [{j for j in range(n) if b & (1 << j)} for b in range(2**n)]
        for rows in product(product(range(-4, n), repeat=2), repeat=n):
            verify(rows, masks, c, edges)
        summary.append(c)
    c = Counter()
    for u, v in edges:
        for b in range(max(u, v), 9):
            for m in range(1, 21):
                assert m <= b or m > u
                for r in range(m+1):
                    if m > b and r <= u:
                        continue
                    if not r:
                        assert m <= b
                        c["terminal"] += 1
                    else:
                        assert m <= b or r-1 > v
                        c["peel"] += 1
    assert (3, 2) in edges
    return dict(by_size=summary, edges=sorted(edges), ranks=c)


if __name__ == "__main__":
    print(json.dumps(dict(assembler=dispatch(), delay=driver(), graph=graphs()),
                     sort_keys=True, indent=2))
