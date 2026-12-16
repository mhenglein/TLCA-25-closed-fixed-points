"""Rotating identities and delayed failure of the mass test (§79).

Small checks of the actual beta paths, costs and coefficients. Python
3.10+, single process. Use the small generators, as in shared_gate.
"""
from collections import Counter
from fractions import Fraction
from itertools import count

from box_words import number, plain, stats, words
from check import ap, counts, fields, i, ident, lam, normal, parse, spine, step
from direct_words import find, gate, p, sides
from origin_cycles import at, origins
from shared_gate import shared, verify
from single_gate import label
from swap_streams import tagged


def histogram(w, level=0):
    a = Counter()
    for letter in w:
        if isinstance(letter, int):
            a[level, letter] += 1
        else:
            a.update(histogram(letter, level+1))
    return a


def guard(k, n):
    names = [f"t{j}" for j in range(n)]
    v = names[-1]
    rec = "("+" ".join([v, "r", "r", v]+names[:-1])+")"
    body = "(λs.s "+" ".join(shared(v, rec, side) for side in sides)+")"
    for t in reversed(names):
        body = f"({t} {body})"
    for j in reversed(range(k)):
        inner = f"(({v} (λw.w (λa b.z)) ({v} z t{j})) t{j})"
        body = f"({v} (λw.w (λa b.{body})) {inner})"
    r = step(ap(parse("λz r "+" ".join(names)+"."+body), gate[0]))
    assert normal(r) and normal(step(ap(r, r)))
    return ap(i, r, r, *([i]*n))


def heads(t, n, loc=()):
    for _ in range(n):
        path = loc
        v = at(t, loc)[1]
        while not lam(v[0][1]):
            path += (0,)
            v = v[0][1]
        assert plain(at(t, path)) != gate
        t = tagged(t, path)
    return t


def ordinary(x, side):
    fld = step(ap(parse(f"λx.{label(ident, 'x', side)}"), x))
    op, args = spine(fld[0])
    assert op == i and len(args) == 6
    args[-1] = step(args[-1])
    return (ap(*args),)


def bounds(k, n):
    # Both children have identical rotation. Equal splitting starting
    # at 0 funds the indicated prefix in all branches.
    factor = [Fraction(16 if j < k else 1, 4) for j in range(n)]
    x = 1
    for j in range(n):
        assert x >= 1
        x *= factor[j]
    for offset in range(n):
        m = 1
        for j in range(n):
            # Total of both children per unit at this source.
            m *= 2*factor[(offset+j) % n]
        assert m == x*2**n
    if n == 2*k:
        assert x == 1
    else:
        assert n == 2*k+1 and x == Fraction(1, 4)
    stats["horizons"] += 1


def proof(k, n):
    x = guard(k, n)
    root = number(x, count())
    ids = [at(root, (0,)*(n-1-j)+(1,))[0][-1] for j in range(n)]
    first = at(root, (0,)*(n+2))[0][-1]
    group = {*ids, first}
    assert len(group) == n+1
    u = heads(root, n+2)
    blocks = [(0, 1, 0, 1, 0, 0)*j+(1,) for j in range(k)]
    for b in blocks:
        u = heads(u, 1, b+(0, 1, 0))
    opened = []
    for extra in ((0, 1), ()):
        # All price-bearing sites in one round are disjoint.
        for j, b in enumerate(blocks):
            loc = b+extra
            assert plain(at(u, loc)) == gate
            assert at(u, loc+(1,))[0][-1] == ids[j]
            opened.append(at(u, loc)[0][-1])
            u = tagged(u, loc)
            stats["actual openings"] += 1
        if extra:
            for b in blocks:
                u = heads(u, 5, b)
    u = heads(u, 5*k+n)
    assert lam(u[1])
    h = histogram(u[0])
    assert all(h[1, s] >= 1 for s in ids)
    assert len(set(opened)) == 2*k
    assert set(opened) <= {letter for depth, letter in h}
    stats["opening letters at root"] += len(opened)
    for loc in ((0, 0, 1, 0), (0, 1, 0)):
        u = heads(u, 3, loc)
    for fld, side in zip(fields(plain(u)), sides, strict=True):
        assert fld == ordinary(x, side)
        stats["ordinary fields"] += 1
    us = list(find(plain(u), x))
    assert len(us) == 2
    outer = Counter(origins(u))
    expected = {(ids[j-1], z) for j, z in enumerate(ids)} | {(ids[-1], first)}
    for path in us:
        w = at(u, path)
        outer.subtract(origins(w))
        edges = {(s, z) for s, z in zip(origins(w), origins(root), strict=True)
                 if s in group}
        assert edges == expected
        stats["arrows"] += len(edges)
        # Each child word is just one fresh letter. Check linear
        # inequalities for the two possible shallow bracket depths.
        for s, lab in enumerate(words(w)):
            assert lab and all(isinstance(j, int) for j in lab)
            for depth in (0, 1):
                child = int(depth == 1 and s in ids)
                parent = sum(depth == 1 and t in ids for t in lab)
                assert parent >= child and len(lab) >= 1+child
                stats["letter tests"] += 1
    assert all(outer[s] == 0 for s in group)
    bounds(k, n)


def control(path):
    v = number(p, count())
    for j, side in enumerate(path):
        v = heads(v, 2)
        assert plain(v) == gate
        v = tagged(v, ())
        h = histogram(v[0])
        a = Counter()
        for (d, _), m in h.items():
            a[d] += m
        assert a == {0: 2, 1: 2, 2: j+3, 3: j+1}
        stats["shallow controls"] += 1
        pos = (0, 0, 1) if side == 0 else (0, 1)
        q, = find(plain(at(v, pos)), p)
        v = at(v, pos+q)


if __name__ == "__main__":
    verify()
    assert counts["standard and diagonal probes"] == 6
    for k in (1, 2):
        for n in (2*k, 2*k+1):
            proof(k, n)
    for path in ((0,)*7, (1,)*7, (0, 1)*4):
        control(path)
    print("PASS", stats, "and six probes")
