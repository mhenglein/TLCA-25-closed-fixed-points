"""Two-field, multi-proof checks in §77. Python 3.10+, no dependencies.

Use the small generators of shared_gate and the post-decoding output at
the indicated first slot. All term comparisons use beta, without eta.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import count
from box_words import number, plain, fire, words, stats
from check import ap, counts, fields, i, ident, pair, parse, shift, spine, step
from direct_words import d, find, gate, mark, p, sides
from origin_cycles import at, heads, literal, origins
from shared_gate import enter, verify
from single_gate import label


def tuple_of(xs):
    return (ap(0, *(shift(x, 1) for x in xs)),)


def perm(size):
    return [size*i+j for j in range(size) for i in range(size)]


def transpose(z, size):
    n = size*size
    w = tuple_of(n-1-j for j in perm(size))
    for _ in range(n):
        w = (w,)
    return ap(z, w)


def replace(t, path, replacement):
    if not path:
        return replacement
    w, u = t
    return w, tuple(replace(c, path[1:], replacement) if j == path[0] else c
                    for j, c in enumerate(u))


def component(j, n):
    return (0,)+(0,)*(n-j-1)+(1,)


def expose(t, marked):
    # Two successive rounds at one designated P, first at the root,
    # then simultaneously in the two recursive calls.
    assert plain(t) == p
    paid = []
    for level in range(2):
        paths = list(find(plain(t), p))
        assert len(paths) == 2**level
        ids = set()
        for path in paths:
            t = heads(t, path, 2)
            g = at(t, path)
            assert plain(g) == gate
            ids.add(g[1][1][0][-1])
            if marked:
                t = mark(t, path)
        assert len(ids) == 1
        paid.extend(ids)
        for path in paths:
            t = fire(t, path)
    assert len(set(paid)) == 1
    return t, paid


def term(m):
    # An actual fixed spelling of the small constant-print operator.
    s_half = parse("λr h.h "+" ".join(label(ident, "(r r)", side) for side in sides))
    s = ap(s_half, s_half)
    assert step(s) == pair(*(step(ap(parse("λx."+label(ident, "x", side)), s))
                             for side in sides))
    rec = ap(2, 2, 1, transpose(0, m))
    aux = ap((s,), 1)
    r = (((pair(*(literal(side, rec, aux) for side in sides)),),),)
    y = tuple_of(ap(i, d, d, u) for u in reversed(range(m)))
    z = tuple_of(m-1-j for j in range(m) for _ in range(m))
    term = ap(r, r, y, z)
    for _ in range(m):
        term = (term,)
    init = number(ap(term, *([i]*m)), count())
    ids = [at(init, (0,)*(m-1-j)+(1,))[0][-1] for j in range(m)]
    base = heads(init, (), m)
    assert plain(base) == ap(r, r, tuple_of([p]*m), tuple_of([i]*(m*m)))
    return base, ids, s


def test_proof(base, ids, s, j):
    m = len(ids)
    path = (0, 1)+component(j, m)
    target = at(base, path)
    a, paid = expose(target, True)
    b, same = expose(target, False)
    assert paid == same == [ids[j], ids[j]]
    right = replace(base, path, b)
    left = heads(replace(base, path, a), (), 3)
    # Two disjoint instances of the exact transposition.
    matrix = plain(right)[1]
    pos = list(find(plain(left), transpose(matrix, m)))
    assert len(pos) == 2
    for k in pos:
        h = at(left, k)
        done = heads(h, (), 1+m*m)
        assert plain(done) == enter(plain(h), 1+m*m) == matrix
        left = replace(left, k, done)

    # Independently check the completed ordinary templates. The first
    # slot is the stated vacuous output after advancing the same P.
    y = plain(right)[0][1]
    assert len(list(find(y, p))) == m-1+4
    aux = ap((s,), y)
    assert step(aux) == s
    for field, side in zip(fields(plain(left)), sides, strict=True):
        wanted = literal(side, plain(right), aux)
        assert field == wanted
        assert spine(wanted[0])[1][3] == (0, aux)
        stats["finished field checks"] += 1
    extras = list(find(plain(left), aux))
    assert len(extras) == 2
    for site in extras:
        assert any(-1 in w for w in words(at(left, site)))

    # Every one of the m^2 edges really occurs, including the charged loop.
    locs = list(find(plain(left), plain(right)))
    assert len(locs) == 2
    full = {(x, y) for x in ids for y in ids}
    for path in locs:
        a = at(left, path)
        edges = set(zip(origins(at(a, (1,))), origins(at(right, (1,))), strict=True))
        assert full <= edges
        assert (ids[j], ids[j]) in edges
        stats["matrix edges"] += len(full)
    stats["two-round proofs"] += 1


def costs(m, rounds):
    # Average one-step dual with both fields equally weighted.
    scale = 4**rounds
    for s in range(m):
        c = sum(Q(scale if s == i else 1, 4*m) for i in range(m))
        assert c == Q(m-1+scale, 4*m)
    return c


def checks():
    assert costs(6, 2) == Q(7, 8)
    assert costs(5, 2) == 1
    assert costs(4, 2) > 1
    # In the five-way boundary case, every child can have a uniform
    # vector. A source sends its entire capacity equally to both fields
    # and all five targets. Check the row and column capacities exactly.
    for j in range(5):
        f = {(s, i, z): Q(16 if s == j else 1, 100)
             for s in range(5) for i in range(2) for z in range(5)}
        for s in range(5):
            assert 2*sum(f[s, i, z] for i in range(2) for z in range(5)) == (
                Q(16 if s == j else 1, 5))
        for i in range(2):
            for z in range(5):
                assert sum(f[s, i, z] for s in range(5)) == Q(1, 5)
                stats["boundary columns"] += 1
    # An actual P has one paid charge and the necessary identity self-edge.
    u = number(p, count())
    s = at(u, (1,))[0][-1]
    w = heads(u, (), 2)
    assert plain(w) == gate and at(w, (1,))[0][-1] == s
    exposed = fire(w, ())
    calls = list(find(plain(exposed), p))
    assert len(calls) == 2
    for c in calls:
        assert at(exposed, c+(1,))[0][-1] == s
        stats["protected edges"] += 1
    assert costs(1, 1) == 1


if __name__ == "__main__":
    verify()
    checks()
    b, ids, s = term(6)
    for j in range(6):
        test_proof(b, ids, s, j)
    print("probes", counts["standard and diagonal probes"], dict(stats))
