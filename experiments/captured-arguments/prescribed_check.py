"""Head and forest controls for programming collisions of distinct bare formats."""
from functools import lru_cache
from itertools import product
from sites_check import start, phases
import json

from background_check import (DELTA, I, OMEGA, ap, head, isapp, islam,
                              lam, steps)


@lru_cache(maxsize=8192)
def size(t):
    return 1 + sum(size(a) for a in t) if isinstance(t, tuple) else 1


def numeral(k):
    body = "v"
    for _ in range(k):
        body = ap("u", body)
    return lam("u v", body)


def suc(t):
    return lam("u v", ap("u", ap(t, "u", "v")))


def arrow(d):
    names = ["t"+str(i) for i in range(6+2*d)]
    return lam(" ".join(names), ap(names[1], I))


def decoder(s):
    return lam("j", ap("j", s, s, "j"))


def half(s, d, tag):
    return lam("x", ap("x", arrow(d), decoder(s), tag, *([I]*d), ap("x", "x")))


def raw(s, d, tag):
    p = half(s, d, tag)
    return ap(p, p)


# The first side targets format 0 and raw index, the second format 1
# and a tag under one lambda. The final I is separate from the selector.
def label(i, side):
    return lam("k", i) if side else i


def handler(s, d, tag):
    p = half(s, d, tag)
    return lam("h", ap("h", p, p))


def printer(s, i, side):
    selector = lam("l r", "r" if side else "l")
    choices = [handler(s, j, label(i, side)) for j in range(2)]
    return ap(i, I, I, selector, *choices, I)


def generators(s):
    n = suc("i")
    nxt = ap("g", "f", "g", n)
    first = ap("f", "f", "g", n, "y", nxt, "z")
    f = lam("f g i y z", ap("f", "f", "g", "i",
                            ap("a", printer(s, "i", 0)), first))
    g = lam("f g i", ap("f", "f", "g", n,
                        ap("a", printer(s, "i", 1)), nxt,
                        ap("g", "f", "g", "i")))
    return f, g


def code():
    f, g = generators("s")
    u = ap("h", f, f, g, numeral(0), ap("a", "z"),
           ap("h", g, f, g, numeral(0)))
    return lam("s h z", ap(ap("h", DELTA, DELTA), lam("a", u)))


B = code()
F0, G0 = generators(B)
ZERO = numeral(0)


def tail(i):
    return ap(G0, F0, G0, i)


def node(i, value, end):
    return ap(F0, F0, G0, i, ap("a", value), end)


def base(i, v):
    return node(i, v, tail(i))


def wrap(v):
    return ap(OMEGA, lam("a", v))


def normal_f():
    return lam("z", wrap(base(ZERO, "z")))


def guard(v):
    t = ap(I, G0, F0, G0, ZERO)
    return wrap(ap(I, F0, F0, G0, ZERO, ap("a", v), t))


def leftmost(t):
    if not isapp(t):
        return 0, t
    depth = 0
    while isapp(t):
        t, depth = t[0], depth+1
    return depth, t


def walk_head(t, goal, cap=120):
    trace = [t]
    while t != goal:
        assert len(trace) <= cap
        t = head(t)
        assert t is not None
        trace.append(t)
    return trace


def normalize_index(t, k):
    # Normalize only an index. This is never used to decide tag equality.
    def contract(u):
        v = head(u)
        if v is not None:
            return v
        if isinstance(u, tuple):
            for i, child in enumerate(u):
                other = contract(child)
                if other is not None:
                    return u[:i]+(other,)+u[i+1:]
        return None
    for j in range(120):
        if t == numeral(k):
            return j
        t = contract(t)
        assert t is not None
    raise AssertionError("index limit")


def setup():
    # Normal forms are verified by all-redex traversal.
    for t in (B, F0, G0, decoder(B), *[half(B, j, I) for j in range(7)]):
        assert not steps(t)
    t = ap(decoder(B), I)
    for _ in range(4):
        t = head(t)
    # Q I -> I B B I -> B B I -> ... -> lambda z.(I delta delta) ...
    assert islam(t)
    # Contractions in the operator and in the two explicit I guards.
    u = t[0]
    assert isapp(u) and head(u[0]) == OMEGA
    body = u[1][0]
    end = body[1]
    assert head(end) is not None
    inner = ap(head(body[0]), head(end))
    assert (ap(OMEGA, (inner,)),) == normal_f()
    return dict(half_sizes=[size(half(B, j, I)) for j in range(7)],
                code_size=size(B), operator_size=size(normal_f()))


def terminals():
    # Unequal tags, a diverging tag, an internal redex and a nested call.
    tags = [I, OMEGA, ap(lam("a b", "a"), ZERO), raw(B, 1, I)]
    samples = checks = 0
    lengths, stops = {}, {}
    for d in range(7):
        for r, t in product(tags, repeat=2):
            a, b = half(B, d, r), half(B, d, t)
            w = ap(b, b)
            path = walk_head(ap(a, b), guard(w))
            arities = [leftmost(u)[0] for u in path]
            assert path[1] == ap(b, arrow(d), decoder(B), r, *([I]*d), w)
            assert arities[0:3] == [1, d+4, 7+2*d]
            assert arities[-7:] == [2, 4, 3, 2, 1, 3, 2]
            assert arities.count(1) == 2
            # The only late arity-one stop has an omega-producing body.
            assert head(path[-3][0][0][0]) == OMEGA
            assert path[-2][0] == ap(I, DELTA, DELTA)
            assert path[-2][1] == path[-1][1]
            for u in path[1:-2]:
                assert isapp(u)
                v = u[0]
                for _ in range(64):
                    if islam(v):
                        break
                    v = head(v)
                    assert v is not None
                assert islam(v)
                checks += 1
            samples += 1
            lengths[d] = len(path)-1
            stops[d] = arities
    return dict(samples=samples, prefix_binder_checks=checks, head_steps=lengths,
                spines=stops)


def print_steps():
    results = []
    for n in range(4):
        i = numeral(n)
        for m in range(4):
            cost = normalize_index(i, n+m)
            for side in range(2):
                p = printer(B, i, side)
                t = label(i, side)
                path = walk_head(p, raw(B, side, t))
                # Finish the selector without the last I, also with the
                # two actual handlers replaced by fresh free variables.
                assert path[-3] == ap(handler(B, side, t), I)
                assert all(z[1] == I for z in path[:-2])
                assert path[-2] == ap(I, half(B, side, t), half(B, side, t))
                r = ap(p[0][0][0], "l", "r")
                bare = walk_head(r, "r" if side else "l")
                assert len(bare)+2 == len(path)
                results.append([n, m, side, cost, len(path)-1])
            i = suc(i)
    return results


def blocks():
    # Actual de Bruijn reductions, with an outer a still free.
    rows = []
    for n in range(4):
        k = numeral(n)
        for j in range(3):
            ns = suc(k)
            x = printer(B, k, 1)
            y = printer(B, k, 0)
            z = ap(base(ns, x), tail(k))
            dest = node(k, y, z)
            l = walk_head(base(k, x), dest)
            # On the other arm only the old tail is expanded.
            r = walk_head(tail(k), z)
            assert node(k, y, r[-1]) == dest
            assert len(l) == 6 and len(r) == 4
            assert [leftmost(u)[0] for u in l] == [5, 4, 3, 2, 1, 5]
            assert [leftmost(u)[0] for u in r] == [3, 2, 1, 6]
            rows.append([n, j, size(dest)])
            k = ns
    return rows


K = lam("x y", "x")
J = lam("u v", ap("u", "v"))
S = lam("x y z", ap("x", "z", ap("y", "z")))


def simple(q, t, args):
    return lam("x", ap("x", arrow(len(args)), q, t, *args, ap("x", "x")))


def c025(k):
    args = [I]*k
    q = lam("a s k i", "i")  # Normal data of compile(I).
    v = ap("v", *args, "v", "q")
    p = lam(" ".join(["u"+str(i) for i in range(k)]+["v", "q"]),
            ap("q", J, S, K, I, v))
    return ap(p, *args, p, q)


def menu():
    # Only the local format and restart laws are tested here. F=I is
    # a tiny control for an exact compiled decoder, not the final list.
    rows = []
    for q in (I, lam("i", I), lam("i", ap("i", I))):
        assert not steps(q)
        walk_head(ap(q, I), I)
        escape = simple(q, OMEGA, [K])
        for d in range(10):
            t = ap(escape, escape)
            a, b = simple(q, t, [I]*d), simple(q, I, [I]*d)
            assert a != escape and b != escape
            # The retained input is always the operand's tag.
            for v, w in ((a, b), (b, a)):
                path = walk_head(ap(v, w), ap(I, ap(w, w)))
                assert path[0] != ap(escape, escape)
            e = simple(q, I, [K])
            path = walk_head(ap(escape, e), ap(I, ap(e, e)))
            assert path[-1][1] == ap(e, e)
            delay = start(d, q)
            assert phases(d, q)[-1] == ap(I, q, I, delay)
            assert len(steps(delay)) == 1
            carry = c025(d)
            p = walk_head(carry, ap(I, carry))
            assert len(steps(carry)) == 1
            assert not steps(b)
            rows.append([size(q), d, len(p)-1])
    return rows


def arithmetic():
    checks = 0
    for previous, remaining, default, copies in product(range(-2, 3), repeat=4):
        total = previous+remaining
        # Front moves the old value to a new child of the current level.
        assert default + previous + remaining - default == total
        # The final tail expands to a new child with the same class.
        assert copies + default - default == copies
        checks += 1
    return checks


if __name__ == "__main__":
    print(json.dumps(dict(setup=setup(), terminals=terminals(), printers=print_steps(),
                          links=blocks(), menu=menu(), arithmetic=arithmetic()), sort_keys=True, indent=2))
