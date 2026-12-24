"""Finite controls for canonical-spectrum.md. Run from the repository root.

For n=0..8 use the closure machine in rigid_carrier to replace each
individual subtree of either half by a fresh stuck symbol. Then use an
independent de Bruijn reducer with *all* contractions enabled to inspect
the first opening, including contractions under abstractions and stutters.
Neither test proves the uniform depth bound or constructs a list classifier.
"""
from collections import Counter
from rigid_carrier import I, ap, cuts, demand, lam

J = lam("v", ("v", "v"))
OMEGA = (J, J)


def cell(kind, arg):
    if kind == "free":
        return ("free", arg)
    if kind == "omega":
        return (OMEGA, arg)
    assert kind == "binder"
    return lam("h", ("h", arg))


def half(n, kind):
    body = lam("z", cell(kind, ("z", "z")))
    if n == 0:
        return body
    # The shared cuts helper rebuilds binders from single-character names.
    ds = [chr(ord("A") + i) for i in range(n)]
    for d in reversed(ds):
        body = (d, body)
    a = lam(["a"] + [chr(ord("J") + i) for i in range(n)] + ["c"] + ds, body)
    return lam("x", ap("x", a, *([I] * n), "x"))


def probe(p, kind):
    assert demand((p, p), kind, 5) == ("limit", 5)
    counts = Counter()
    for pos, term in cuts(p):
        for side, trial in enumerate(((term, p), (p, term))):
            status, depth = demand(trial, kind, 4)
            assert status == "stop", (kind, side, pos, depth)
            counts[depth] += 1
    return counts


# An abstraction is a singleton tuple. Free names are strings.
def db(t, ctx=()):
    if isinstance(t, str):
        return ctx.index(t) if t in ctx else t
    if len(t) == 3:
        return (db(t[2], (t[1],) + ctx),)
    return tuple(db(s, ctx) for s in t)


def shift(t, by, cut=0):
    if isinstance(t, int):
        return t + by if t >= cut else t
    if isinstance(t, tuple):
        return tuple(shift(s, by, cut + (len(t) == 1)) for s in t)
    return t


def subst(t, arg, depth=0):
    if isinstance(t, int):
        return shift(arg, depth) if t == depth else t - int(t > depth)
    if isinstance(t, tuple):
        return tuple(subst(s, arg, depth + (len(t) == 1)) for s in t)
    return t


def scoped(t, d=0):
    if isinstance(t, int):
        return 0 <= t < d
    if isinstance(t, tuple):
        return all(scoped(s, d + (len(t) == 1)) for s in t)
    return t == "free"


def steps(t):
    if not isinstance(t, tuple):
        return
    if len(t) == 2 and isinstance(t[0], tuple) and len(t[0]) == 1:
        yield subst(t[0][0], t[1])
    for i, sub in enumerate(t):
        for child in steps(sub):
            yield t[:i] + (child,) + t[i + 1:]


def opening(p, kind):
    start = db((p, p))
    target = db(cell(kind, (p, p)))
    seen = {target}
    stack = [start]
    edges = Counter()
    while stack:
        t = stack.pop()
        if t in seen:
            continue
        seen.add(t)
        assert scoped(t) and len(t) == 2 and t[1] == db(p)
        moves = set(steps(t))
        if t in moves:
            assert kind == "omega"
            edges["stuttering_states"] += 1
            moves.remove(t)
        assert moves
        for u in moves:
            if u == target:
                assert t[0] == db(half(0, kind))
            edges["moves"] += 1
            stack.append(u)
    edges["pending_states"] = len(seen) - 1
    return edges


def main():
    for kind in ("free", "binder", "omega"):
        totals = Counter()
        for n in range(9):
            p = half(n, kind)
            if kind != "omega":
                totals += probe(p, kind)
            totals += opening(p, kind)
        print(kind, dict(totals))


if __name__ == "__main__":
    main()
