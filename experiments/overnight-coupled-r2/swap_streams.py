"""Check swapped streams and nested labels of a protected call (§48).

Python 3.10+, small one-process fixture. Do not replace a failed
test by a nonconversion claim. No enumeration of printers.
"""
from itertools import count

from box_words import bind, fire, number, plain, prefix, stats
from check import ap, counts, fields, i, lam, pair, parse, step, sub
from direct_words import after, find, gate, mark, p, rule, sides, start, stream
from origin_cycles import at, heads, origins
from power_paths import fixture
from shared_gate import shared
from single_gate import label

def tagged(t, path):
    w, u = t
    if path:
        return w, tuple(tagged(c, path[1:]) if j == path[0] else c
                        for j, c in enumerate(u))
    (d, (m,)), v = u
    result = prefix(w + (d,), bind(m, v))
    assert plain(result) == sub(plain(m), plain(v))
    stats["nested contractions"] += 1
    return result


def read_source(w):
    # At each of the three levels, descend into the longest tag.
    for _ in range(3):
        ds = [v for v in w if isinstance(v, tuple)]
        w = max(ds, key=len)
        assert sum(len(t) == len(w) for t in ds) == 1
    return w[-1]


def track(bits, offset):
    call = number(p, count(offset))
    source = at(call,(1,))[0][-1]
    for n, side in enumerate(bits):
        node = call
        for path in ((0,0), (0,), ()):
            node = tagged(node, path)
        assert plain(node) == step(gate)
        # The initial call has two literal I's with different sources.
        first = at(call,(0,0,0))[0][-1]
        assert read_source(node[0]) == first
        assert (first == source) == (n >= 1)
        stats["source readings"] += 1
        # The recursive argument is the unique P in this field.
        loc = (0,0,1) if side == 0 else (0,1)
        found, = find(plain(at(node,loc)), p)
        call = at(node, loc+found)
        assert plain(call) == p
        assert at(call,(1,))[0][-1] == source
        assert len(at(call,(1,))[0]) == n+2
    return source


def test(rotate):
    args = "(λh.h p z) (λh.h p v)" if rotate else "(λh.h p v) (λh.h p z)"
    code = "λp r v z.v (λx y.x (λa b h.h " + " ".join(
        shared(" (λj.j) ", "(r r " + args + ")", side) for side in sides) + "))"
    n = step(ap(parse(code), p))
    x = ap(n, n, start, start)
    orig = number(x,count())
    locs = ((0,1), (1,))
    paid = [at(orig,loc+(1,1))[0][-1] for loc in locs]
    assert len(set(paid)) == 2

    left = orig
    right = orig
    for loc in locs:
        # C(P) -> C(G I) on the left, C(P) -> u on the right.
        left = heads(left,loc+(1,),2)
        assert plain(at(left,loc+(1,))) == gate
        left = mark(left,loc+(1,))
        right = heads(right,loc,2)
    for loc in locs:
        left = fire(left,loc+(1,))
        assert plain(at(left,loc)) == ap(stream, stream, step(gate))
    assert plain(right) == ap(n,n,after,after)

    # Apply N, expose the first stream cell, use both selectors.
    left = heads(left,(),3+2+1+2+1+2)
    assert lam(left[1]) and -1 in left[0]
    for loc in ((0,0,1,0),(0,1,0)):
        left = heads(left,loc,3)
    for fld, side in zip(fields(plain(left)),sides,strict=True):
        expect = step(ap(parse(f"λx.{label(' (λj.j) ', 'x', side)}"),plain(right)))
        # Remove only the two initial I gates of the ordinary field.
        t = expect[0]
        ops = []
        while not lam(t[0]):
            ops.append(t[1])
            t = t[0]
        t = step(t)
        ops[0] = step(ops[0])
        assert (ap(t,*reversed(ops)),) == fld
        stats["ordinary fields"] += 1
    assert rule(left,(right,right)) == (False,False)
    us = list(find(plain(left),plain(right)))
    assert len(us) == 2
    for path in us:
        arrows = set(zip(origins(at(left,path)),origins(right),strict=True))
        assert set((a,b) for a,b in arrows if a in paid and b in paid) == {
            (paid[j],paid[int(rotate)^j]) for j in (0,1)}
        assert all((a,a) in arrows for a in paid) == (not rotate)
        stats["two charged origins"] += 1
    print("swap", rotate, "both fields", "two-cycle" if rotate else "two loops")


if __name__ == "__main__":
    fixture()
    assert counts["standard and diagonal probes"] == 6
    for bits in ((0,)*6,(1,)*6,(0,1)*3,(1,0)*3):
        a,b = [track(bits,start) for start in (0,100000)]
        assert a != b
    test(True)
    test(False)
    print("PASS",stats,"and six probes")
