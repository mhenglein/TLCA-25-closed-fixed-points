"""Finite challenges to route-c-unpadded.md. Two implementations of beta."""
from functools import lru_cache

import beta
from check import terms
from feedback_rows import apply
from held import both, prefix
from trace_width import I, K, OMEGA

N = beta.parse(r"\a b c d e f.a b c d e f")
Z = (OMEGA, I)
Y = (OMEGA, K)


def shield(t):
    # The first argument of the bound head, only at arity one or two.
    if beta.lam(t):
        v = t[0]
        if beta.app(v) and v[0] == 0:
            return (0, 1)
        if beta.app(v) and beta.app(v[0]) and v[0][0] == 0:
            return (0, 0, 1)
    return None


@lru_cache(maxsize=16384)
def outside(t, omit=()):
    if isinstance(t, int):
        return 0
    rest = []
    cut = omit or shield(t)
    for i, sub in enumerate(t):
        if cut and cut[0] == i:
            if len(cut) > 1:
                rest.append(outside(sub, cut[1:]))
        else:
            rest.append(outside(sub))
    return max([prefix(t)] + rest)


def phases():
    for n in range(5):
        q = I
        for _ in range(n+4):
            q = (q,)
        # Literal guard at R=I, with i=0 and a=1.
        v = ((apply(0, (apply(1, I, (2, 2)),), N),),)
        j = (apply(0, q, *([I]*n), v, 0, I),)
        t = j, j
        for _ in range(2*n+8):
            assert outside(t) >= 6
            edges = both(t)
            assert len(edges) == 1
            t = edges[0][1]
        assert t == ((apply(0, (apply(1, I, (j, j)),), N),), I)
    print("60 unique-redex phases with exposed tag")


def packet(t):
    return ((0, beta.lift(t, 1)),)


def binary(k, t):
    return (apply(0, beta.lift(k, 1), beta.lift(t, 1)),)


def stages():
    # Keep (684) and both displays. Use short padded successor and W.
    # Stress untyped data under substitution for p and under a pending binder.
    i, j = r"(\x.x)", r"(\u x.x)"
    tag = r"(\a b c d e f.a b c d e f)"
    omega = r"((\x.x x) (\x.x x))"
    c = rf"(\b.b (p {i} {tag}))"
    w = rf"({j} {i} ({omega} (h h {c})))"
    d = rf"(\b.b (p {i} {tag}) {w})"
    s = rf"({j} {i} p)"
    f = rf"(\f g p v w.f f g p (a {c}) ((f f g {s} v (g f g {s})) w))"
    g = rf"(\f g p.(f f g {s} (a {d}) (g f g {s})) (g f g p))"
    h = beta.parse(rf"\h x a.{f} {f} {g} {j} (a x) ({g} {f} {g} {j})")
    t = apply(h, h, packet(N))
    assert outside(t) == 5
    layers = 0
    for _ in range(7):
        edges = both(t)
        for _, u in edges:
            assert outside(u) <= 5
        layers += len(edges)
        t = edges[0][1]
    assert outside(packet(N)) == outside(binary(N, I)) == 1
    assert outside(binary(I, N)) == 6
    # Padded pending binders can give the same binary shape. The data
    # argument is always second, so it remains visible.
    assert outside(((apply(0, I, N),), I)) == 6
    assert outside((packet(N), I)) == 1
    assert outside(dict(both((packet(N), I)))[()]) == 6
    print(layers, "shell edges, wrong-slot and consumed-display controls")


def replace(t, x, y, depth=0):
    if isinstance(t, int):
        return x if t == depth else y if t == depth+1 else t
    return tuple(replace(u, x, y, depth+beta.lam(t)) for u in t)


def pullback():
    # Two distinct closed zero fillers. Each side may reduce internally.
    # Verify the residual diagram at every external contraction.
    s = I, Z
    r = I, Y
    total = internal = 0
    for n in range(1, 7):
        for t in terms(n, 2):
            opens = {p: v[0][0] for p, v in both(((t,),)) if p[:2] == (0, 0)}
            for a, b in [(s, r), (r, s)]:
                for pos, u in both(replace(t, a, b)):
                    key = (0, 0)+pos
                    if key in opens:
                        assert u == replace(opens[key], a, b)
                        total += 1
                    else:
                        q = t
                        for j in pos:
                            if isinstance(q, int):
                                break
                            q = q[j]
                        assert isinstance(q, int)
                        internal += 1
    # Nonzero fillings can create an exterior contraction with no open step.
    assert not list(beta.steps((0, 1)))
    assert dict(both(replace((0, 1), I, Z)))[()] == Z
    print(total, "external contractions and", internal, "internal contractions")


if __name__ == "__main__":
    phases()
    stages()
    pullback()
