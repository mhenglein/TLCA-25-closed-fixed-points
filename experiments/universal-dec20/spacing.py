"""The two open axes and the code in sections 91-92.

The literal contractions are on the stage terms of FrontierResearch.Stages.
Finite block tests are abstract. They do not implement the c.e. classifier
or give a model of lambda calculus. A bounded failure is UNKNOWN.
"""
from collections import Counter
from itertools import product

from flag_blocks import cycles, iterate
from slot_states import abs_on
from zero_power import I, K, O, app, beta, lam, spine, stats

out = Counter()


def head(t, count, address=()):
    for _ in range(count):
        part = t
        for i in address:
            part = part[i]
        h, args = spine(part)
        assert args and isinstance(h, tuple) and len(h) == 1
        t = beta(t, address + (0,)*(len(args)-1))
    return t


def axes(b):
    a, x, f, g, y, z, m, r, free = range(-1, -10, -1)
    e = abs_on([r], b)
    succ = app(I, x)
    A = abs_on([f, g, x, y, z],
               app(f, x, app(a, app(e, x)),
                   app(f, succ, y, app(g, succ), z)))
    B = abs_on([f, g, x],
               app(f, succ, app(a, app(e, app(I, x))),
                   app(g, succ), app(g, x)))
    D = lam(2, app(0, app(1, 1, 0)))
    Y = app(D, D)

    def fix_f(left):
        return app(Y, abs_on([m], app(A, m, left)))

    G = app(Y, abs_on([r], app(B, fix_f(r), r)))
    F = fix_f(G)
    tail = app(G, I)
    one = app(I, I)

    def stage(p, t):
        return app(F, I, app(a, p), t)

    def child(p):
        return app(F, one, app(a, p), app(G, one))

    def code(n, p, q):
        t = app(child(q), tail)
        for _ in range(n):
            t = app(child(b), t)
        return stage(p, t)

    # One incomplete front has a pending binder. One more step
    # restores the stage shape before the new print is simplified.
    for p in (free, K, O):
        left = right = stage(p, tail)
        for n in range(5):
            before = head(left, 7)
            assert len(before[0]) == 1
            left = beta(beta(before, ()), (0, 1, 1))
            assert left == code(n, b, p)
            address = (1,)*(n+1)
            right = head(right, 6, address)
            right = beta(right, address + (0, 0, 1, 1))
            assert right == code(n, p, b)
            out["axis_steps"] += 2


def record(n, x, y, b):
    if x == b or y == b:
        return ("one", y if x == b else x)
    return ("two", n, x, y)


def check(size):
    dom = tuple(range(size))
    systems = {h: cycles(h) for h in product(dom, repeat=size)}
    for (f, pf), (h, ph) in product(systems.items(), repeat=2):
        out["pairs"] += 1
        for b in (x for x in ph if h[x] == x):
            index = {("one", x): x for x in ph}
            out["centres"] += 1
            interior = [(t, z) for t in dom for z in dom if t != b != z]
            for e in range(3):
                at = {t: iterate(h, e, t) for t in dom}
                for j, row in enumerate(product(dom, repeat=len(interior))):
                    # pi = identity. N is specified on the axes.
                    N = dict(zip(interior, row))
                    for t in dom:
                        N[b, t] = N[t, b] = f[at[t]]
                    out["tables"] += 1
                    code = (e, j)
                    for t, z in product(ph, repeat=2):
                        x, y, c = at[t], at[z], N[t, z]
                        if x not in pf or y not in pf or c not in pf:
                            continue
                        key = record(code, x, y, b)
                        assert index.setdefault(key, pf[c]) == pf[c]
                        out[key[0]] += 1


def controls():
    # At f = h = id both choices of the (1,1) entry are possible.
    # Throwing away the gap wrongly equates their keys.
    x, y = record(0, 1, 1, 0), record(1, 1, 1, 0)
    assert x != y and x[2:] == y[2:]
    out["missing_gap"] += 1

    def collision(f, h, N, t, z, defect):
        pf, ph = cycles(f), cycles(h)
        b, e = 0, 1
        x, y = iterate(h, e, t), iterate(h, e, z)
        assert b == h[b] or defect == "anchor"
        assert (t in ph and z in ph) or defect == "inputs"
        assert x in ph and y in ph
        assert (x in pf and y in pf) or defect == "projections"
        assert N[b][z] == f[y] or defect == "left"
        assert N[t][b] == f[x] or defect == "right"
        key = record(7, x, y, b)
        assert key[0] == "one" and key[1] != pf[N[t][z]]
        out[defect] += 1

    ident, flip, zero, one = (0, 1), (1, 0), (0, 0), (1, 1)
    collision(ident, flip, (flip, ident), 1, 1, "anchor")
    collision(ident, zero, (zero, ident), 1, 1, "inputs")
    collision(one, ident, (one, one), 0, 0, "projections")
    collision(ident, ident, (zero, ident), 0, 1, "left")
    collision(ident, ident, (ident, zero), 1, 0, "right")
    # An aperiodic p with h(p) = b permits an exceptional fixed R=b
    # when the final h is not injective.
    assert 1 not in cycles(zero) and zero[1] == 0
    out["missing_injection"] += 1


if __name__ == "__main__":
    for blank in (I, O, app(I, K)):
        axes(blank)
    controls()
    for n in range(1, 4):
        check(n)
    print(dict(sorted(out.items())), dict(stats))
