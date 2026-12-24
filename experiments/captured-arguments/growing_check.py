"""Test survival through adjacent triangles and the two rates of splitting.

The first check records the ancestors of every free occurrence. The second
uses hash-consed de Bruijn syntax, with the ordinary tree step as a cross-check.
No resource bound on the examples is used in the mathematical statement.
"""
from functools import cache
from itertools import product
import json

from directed_check import I, O, DUP, ap, lam, bind, names, raw, sites, step, vr, full
from encoded_check import head
from mixed_check import linear_use

z = vr("z")


@cache
def terms(n, d):
    if n == 1:
        return (z, *(vr(i) for i in range(d)))
    return (*(bind(b) for b in terms(n-1, d+1)),
            *(ap(f, a) for i in range(1, n-1) for f in terms(i, d)
              for a in terms(n-i-1, d)))


def mark(t, sel):
    v, words, rest = step(t, names(t), sel)
    src = {a for a, q in raw(t) if q == z}
    parents = {a: words[a][-1] for a, q in raw(v) if q == z}
    assert set(parents.values()) <= src
    return v, parents, rest


def ladder():
    trials = pairs = positions = copies = losses = 0
    extra = [ap(DUP, ap(DUP, ap(z, z))),
             ap(lam("x y", ap("x", lam("a", ap("x", "a")))), ap(I, z), ap(DUP, z)),
             ap(lam("x", lam("y", ap("x", ap("x", "y")))),
                lam("y", ap(lam("b", "y"), ap(z, "y"))))]
    for n in range(2, 10):
        for t in (terms(n, 0) if n < 9 else extra):
            if not sites(t) or not any(v == z for _, v in raw(t)):
                continue
            old = sorted(sites(t))
            for bits in product((0, 1), repeat=len(old)):
                sel = {a for a, yes in zip(old, bits) if yes}
                u, f, rest = mark(t, sel)
                trials += 1
                m = t
                for _ in range(4):
                    v, g, nxt = mark(u, rest)
                    d, direct, _ = mark(m, sites(m))
                    assert v == d and {a: f[b] for a, b in g.items()} == direct
                    pairs += 1
                    positions += len(g)
                    copies += int(len(g) > len(set(g.values())))
                    losses += int(len(set(g.values())) < len(f))
                    m, u, f, rest = u, v, g, nxt
    assert copies and losses
    return dict(trials=trials, triangles=pairs, positions=positions,
                some_copy=copies, some_loss=losses)


def Q(x, y):
    return ap(O, x, y)


def square(f):
    return lam("u", ap(f, ap(f, "u")))


D = lam("d f z h", Q(ap("f", z), ap("h", "d", "d", square("f"), z, "h")))
f0 = lam("u", Q("u", "u"))
next_slow = ap("h", "d", "d", z, "h")
B = lam("d z h", Q(z, Q(next_slow, next_slow)))


def fast(f, x):
    return ap(I, D, D, f, x, I)


def slow(x):
    return ap(I, B, B, x, I)


def panel(x):
    return Q(fast(f0, x), slow(x))


# Four head contractions carry the single input through the moving list.
U = lam("d a x t", ap("d", "d", "a", "a", Q("x", "t")))


def tail(a):
    r = lam("r", Q(a, ap("r", "r")))
    return ap(r, r)


def cell(a, x, t):
    return ap(U, U, a, x, t)


def slot(a, x):
    return cell(a, x, tail(a))


def axes(a, x, y):
    return cell(a, x, Q(y, tail(a)))


def walk(t, n):
    for _ in range(n):
        p = head(t)
        assert p is not None
        t = step(t, names(t), {p})[0]
    return t


def check_axes():
    a = vr("a")
    d = lam("d", panel(slot(ap("d", "d"), ap("d", "d"))))
    fixed = ap(d, d)
    assert walk(fixed, 1) == panel(slot(fixed, fixed))
    assert walk(tail(fixed), 1) == Q(fixed, tail(fixed))
    assert walk(slot(fixed, z), 4) == axes(fixed, fixed, z)
    assert walk(tail(a), 1) == Q(a, tail(a))
    assert axes(fixed, z, fixed) == cell(fixed, z, walk(tail(fixed), 1))
    delta = lam("d s", panel(slot(fixed, ap("d", "d", "s"))))
    tag = ap(O, lam("a", z))
    tagged = ap(delta, delta, tag)
    assert walk(tagged, 2) == panel(slot(fixed, tagged))
    for u in (delta, fixed, panel(slot(fixed, z)), axes(fixed, z, vr("y"))):
        linear_use(u)
    return dict(fixed_point=1, turn=4, tag_unfolding=2)


# Node keys denote ordinary finite trees. No graph reduction or shared choice.
nodes = []


@cache
def key(*args):
    nodes.append(args)
    return len(nodes)-1


def build(t):
    if t[0] == "v":
        return key(*t)
    return key(t[0], *(build(x) for x in t[1:]))


@cache
def shift(i, by, depth):
    node = nodes[i]
    if node[0] == "v":
        x = node[1]
        if isinstance(x, int) and x >= depth:
            return key("v", x+by)
        return i
    return key(node[0], *(shift(j, by, depth+(node[0] == "L")) for j in node[1:]))


@cache
def beta(i, a, depth):
    node = nodes[i]
    if node[0] == "v":
        x = node[1]
        if not isinstance(x, int) or x < depth:
            return i
        if x == depth:
            return shift(a, depth, 0)
        return key("v", x-1)
    return key(node[0], *(beta(j, a, depth+(node[0] == "L")) for j in node[1:]))


@cache
def dev(i):
    node = nodes[i]
    if node[0] == "v":
        return i
    if node[0] == "@" and nodes[node[1]][0] == "L":
        return beta(dev(nodes[node[1]][1]), dev(node[2]), 0)
    return key(node[0], *(dev(j) for j in node[1:]))


def many(i, k):
    for _ in range(k):
        i = dev(i)
    return i


@cache
def width(i):
    node = nodes[i]
    if node[0] == "v":
        return int(node == z)
    return sum(map(width, node[1:]))


def fan(i, h):
    for _ in range(h):
        i = key("@", key("@", build(O), i), i)
    return i


def rates():
    for t, n in [(fast(f0, z), 10), (slow(z), 12), (slot(O, z), 6),
                 (panel(slot(O, z)), 4)]:
        for _ in range(n):
            i = build(t)
            t = full(t)
            assert build(t) == dev(i)
    slow0 = build(slow(z))
    panel0 = build(panel(z))
    folded = build(panel(slot(O, z)))
    x = build(z)
    u = build(vr(0))
    w = 1
    levels = []
    cut = slow0
    for j in range(8):
        power = 2**j
        def stream(h):
            i = build(ap(I, D, D))
            for a in (key("L", fan(u, h)), x, build(I)):
                i = key("@", i, a)
            return i
        q = fan(x, power)
        assert many(stream(power), 5) == key("@", key("@", build(O), q), stream(2*power))
        assert dev(q) == q and width(q) == 2**power
        assert many(slow0, 4*j) == cut and width(cut) == 2**(j+1)-1
        cut = key("@", key("@", build(O), x), fan(cut, 1))
        assert width(many(build(fast(f0, z)), 5*j)) == w
        if j < 3:
            assert width(many(folded, 5*j)) == width(many(panel0, 5*j))
        levels.append([5*j, w, width(many(slow0, 5*j))])
        w += 2**power
    return levels


if __name__ == "__main__":
    print(json.dumps(dict(triangles=ladder(), axes=check_axes(),
                          rounds_fast_slow=rates()), indent=2, sort_keys=True))
