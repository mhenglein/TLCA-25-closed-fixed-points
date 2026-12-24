"""Falsification attempts for route-c-six.md. Finite tests, pure beta."""
from collections import Counter
from itertools import product

import beta
from held import both, prefix
from rows import D, T0, apply, row, spine
from trace_width import DELTA, I, K, OMEGA
from unpadded import binary, outside, packet

s = r"(\h.t h (\i.i))"
f = beta.parse(rf"\p q a t w v.p p q a t (a (t a)) ((p p q a {s} w (q p q a {s})) v)")
g = beta.parse(rf"\p q a t.p p q a {s} (a (t t)) (q p q a {s}) (q p q a t)")


def stage(r, x, p=f, q=g):
    return apply(p, p, q, r, T0, (r, x), apply(q, p, q, r, T0))


def path(t, p=f):
    # Count pending lambdas before the first literal p p.
    n = 0
    while t != (p, p):
        assert isinstance(t, tuple)
        n += beta.lam(t)
        t = t[0]
    return n


def intact(t, p=f):
    assert beta.app(t)
    return path(t, p)


def probe():
    assert not both(f) and not both(g) and prefix(f) == 6
    depths = Counter()
    for r, x in product((I, K, DELTA, OMEGA), (I, OMEGA)):
        queue = {stage(r, x)}
        for _ in range(3):
            nxt = set()
            for u in queue:
                for _, v in both(u):
                    depths[intact(v)] += 1
                    nxt.add(v)
            queue = nxt
    assert max(depths) >= 10 and 0 in depths
    print(sum(depths.values()), "stage edges, up to", max(depths), "pending lambdas")


def installed():
    # Normal print code mentioning the other generators, including the
    # actual D tag. Vary r even after a partial block under its binder.
    total = 0
    for p, q in ((f, g), row(r"(\i.i)")):
        assert prefix(p) == 6
        t = stage(0, 0, p, q)
        for _ in range(6):
            head, args = spine(t)
            assert beta.lam(head) and args
            for r in (D, stage(I, I)):
                closed = (t,), r
                for pos, u in both(closed):
                    v = u if pos == () else dict(both(u))[()]
                    intact(v, p)
                    total += 1
            t = apply(beta.subst(head[0], args[0]), *args[1:])
    print(total, "receiver orders and head stops")


def exterior():
    a = stage(I, K)
    assert outside(a) >= 6 and outside(packet(a)) == 1
    assert outside(binary(I, a)) >= 6
    # Substitution may put a whole marked stage inside a second mark.
    # At equal exterior steps the inner difference can be forgotten.
    def erase(t):
        if isinstance(t, int):
            return t
        head, args = spine(t)
        if head == f and len(args) == 6:
            return -1
        return tuple(erase(u) for u in t)

    # Church pair eliminator, duplication, erasure, nested marked sites.
    demos = [beta.parse(src) for src in (
        r"\z.z (\d e.e)", r"\z.z z", r"\z.(\r i.i) z",
        r"\z b.b (z (\d e.e))", r"\z.z (\d e.z (\p q.q))")]
    frame = (apply(0, D, stage(0, I)),)
    changed = (apply(0, D, stage(0, K)),)
    assert frame != changed and erase(frame) == erase(changed)
    count = 0
    for demo in demos:
        frontier = {((demo, frame), (demo, changed))}
        for _ in range(5):
            newer = set()
            for left, right in frontier:
                rhs = dict(both(right))
                for pos, v in both(left):
                    # Only compare steps outside the simultaneous stages.
                    t, u = left, right
                    for i in pos + (None,):
                        if (isinstance(t, tuple) and beta.app(t)
                                and spine(t)[0] == f and len(spine(t)[1]) == 6):
                            assert spine(u)[0] == f and len(spine(u)[1]) == 6
                            break
                        if i is None:
                            assert erase(v) == erase(rhs[pos])
                            newer.add((v, rhs[pos]))
                            count += 1
                            break
                        t, u = t[i], u[i]
            frontier = newer
    print(count, "paired exterior steps")


def loop():
    p = beta.parse(r"\p q a t w h.p p q a t w h")
    assert prefix(p) == 6 and not both(p)
    n = 0
    for z in (I, K, OMEGA):
        seed = apply(p, p, I, D, I, I, z)
        v = seed
        for _ in range(6):
            head, args = spine(v)
            assert v[1] == z and beta.lam(head)
            v = apply(beta.subst(head[0], args[0]), *args[1:])
        assert v == seed
        front = {seed}
        for _ in range(7):
            nxt = set()
            for u in front:
                for _, v in both(u):
                    assert beta.app(v) and v[1] == z
                    intact(v, p)
                    nxt.add(v)
                    n += 1
            front = nxt
    print(n, "last-argument checks in the independent example")


if __name__ == "__main__":
    probe()
    installed()
    exterior()
    loop()
