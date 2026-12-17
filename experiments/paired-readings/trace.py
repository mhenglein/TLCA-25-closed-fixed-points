"""Ordered forest comparisons and a literal matching square, Python 3.12."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import runpy

prev = runpy.run_path(str(Path(__file__).resolve().parents[1] / "history-cycles/trace.py"))
(app, lam, lift, I, K, pair, need, head, at, normal, step) = (
    prev[k] for k in ("app", "lam", "lift", "I", "K", "pair", "need", "head",
                      "at", "normal", "step"))
stats = Counter()


def forest(valid, links, dark):
    # For each pair of entering tokens compute the possible relations
    # of their final positions. Bit 1 for same, bit 2 for different.
    names = [-2, -1, 0] + valid  # inert, dark, input, valid fronts
    direct = {(x, y): int(x == y or (min(x, y), max(x, y)) in links)
              for x in names for y in names}
    rel = direct
    for k in range(4, 0, -1):
        front, back = (k, -1) if k in valid else ((-1, -1) if dark else (-2, -2))
        # Enumerate whole local rows with zero, one or two children.
        # Only earlier tokens and the two filler sorts can enter.
        prior = [x for x in names if x < k]
        out = {(x, y): 0 for x in prior for y in prior}
        for size in range(3):
            rows = {x: [[front]*f + [x] + [back]*(size-f)
                        for f in range(size+1)] for x in prior}
            for x, y in out:
                for f, left in enumerate(rows[x]):
                    for g, right in enumerate(rows[y]):
                        if not direct[left[0], right[0]]:
                            continue
                        kids = [rel[l, r] for l, r in zip(left[1:], right[1:])]
                        if all(kids):
                            out[x, y] |= 2 if f != g else (kids[f-1] if f else 1)
        rel = out
    return bool(rel[0, 0] & 2)


def cases(valid, links, dark):
    hits = [i for i in valid if (0, i) in links]
    if len(hits) >= 2:
        return "two"
    if hits:
        j, = hits
        if any(i and i < j and q != j for i, q in links):
            return "three"
        if dark and any(i not in valid for i in range(1, j)):
            return "filler"
    return "none"


def exhaustive():
    for mask in product(range(2), repeat=4):
        valid = [i+1 for i, hit in enumerate(mask) if hit]
        edges = list(combinations([0] + valid, 2))
        for allowed in product(range(2), repeat=len(edges)):
            links = {e for e, bit in zip(edges, allowed) if bit}
            for dark in (False, True):
                kind = cases(valid, links, dark)
                need(forest(valid, links, dark) == (kind != "none"), "criterion")
                stats["dark_" + kind if dark else "inert_" + kind] += 1


omega = lam(1, app(0, 0))
zero = K
left, right = (0, 0, 1), (0, 1)


def succ(t):
    return lam(2, app(0, lift(t, 2)))


def tag(n, v=I):
    return app(v, *([I]*n))


def e(t):
    return app(t, I, lam(1, I))


def back(t):
    return app(e(t), omega, omega)


def generators(a, code=None, n=0):
    # f,g,t,box,tail. Literal isolated normal bodies.
    s = succ(2)
    fresh = back(2) if code is None else raw(2, lift(code, 5), n)
    f = lam(5, app(4, 4, 3, 2, app(lift(a, 5), fresh),
                   app(4, 4, 3, s, 1, app(3, 4, 3, s), 0)))
    s = succ(0)
    g = lam(3, app(2, 2, 1, s, app(lift(a, 3), back(0)),
                   app(1, 2, 1, s), app(1, 2, 1, 0)))
    return f, g


def setup(a, box, v=None, code=None, n=0):
    f, g = generators(a, code, n)
    fh, gh = (f, g) if v is None else (app(v, f), app(v, g))
    return app(fh, f, g, zero, box, app(gh, f, g, zero))


def other(x, v=None):
    return (setup(0, app(0, lift(x, 1)), None if v is None else lift(v, 1)),)


call = app(3, 3, 2, 1, 0)
D = lam(4, pair((app(2, 0, app(0, lift(call, 1))),), other(call, 2)))


def raw(t, l, n):
    return app(e(t), D, D, I, app(e(t), l, l, I), tag(2*n, e(t)))


def decode(t, l, n):
    z = raw(t, l, n)
    for position in [(0,)*5, (0,)+(1,)+(0,)*3, (1,)+(0,)*(2*n)]:
        z = head(z, position, 2)
        if t != zero:
            # Scott succ applied to two arguments returns the
            # successor branch on its predecessor.
            z = head(z, position, 1)
    for position in [(0,)*4, (0, 1, 0, 0)]:
        z = step(z, position)
    return z


def controller(u, s):
    return app(D, D, I, u, tag(s))


def stage(n, l, a, t, box, tail=None):
    f, g = generators(a, l, n)
    return app(f, f, g, t, box, app(g, f, g, t) if tail is None else tail)


def opened(n, l, a, box, s):
    f, g = generators(a, l, n)
    cell = stage(n, l, a, succ(zero), box)
    front = app(a, controller(app(l, l, I), s))
    return stage(n, l, a, zero, front, app(cell, app(g, f, g, zero)))


def literal(d, j):
    n = d*j
    l = lam(4, setup(1, 0, 2, 3, n))
    need(normal(D) and normal(l), "normal halves")
    u = app(l, l, I)
    p = controller(u, 0)

    def c(s):
        return lam(2, opened(n, l, 1, 0, s))

    def layer(i, x):
        return pair((opened(n, l, 0, app(0, lift(x, 1)), 2*n-d*i),), other(x))

    # Literal L -> C_2N. Each new front contains an unevaluated H.
    z = head(u, (), 2)
    z = head(z, (0, 0), 6)
    z = head(z, (0, 0, 1, 1), 1)
    front = (0, 0, 0, 1, 1)
    need(at(z, front) == raw(zero, l, n), "root print")
    need(decode(zero, l, n) == controller(u, 2*n), "front at zero")
    need(decode(succ(zero), l, n) == controller(u, 2*n), "front at one")
    z = head(z, front+(0,)*5, 2)
    z = head(z, front+(0, 1, 0, 0, 0), 2)
    z = head(z, front+(1,)+(0,)*(2*n), 2)
    z = step(z, front+(0,)*4)
    z = step(z, front+(0, 1, 0, 0))
    need(z == c(2*n), "installation")
    need(head(z, front+(1,), n) == c(n), "advance")
    terminal = controller(c(n), n)
    need(head(terminal, (1,), n) == controller(c(n), 0), "tag to I")
    need(head(controller(u, 2*n), (1,), 2*n) == p, "old price witness")
    need(head(controller(c(n), 2*n), (1,), n) == terminal, "second tag")


    def expose(t, path):
        y = head(t, path, 4)
        y = head(y, path+left+(0,), 2)
        y = head(y, path+right+(0,), 1)
        return head(y, path+right+(0, 1), 1)

    need(expose(terminal, ()) == layer(j, terminal), "terminal layer")
    need(head(head(expose(p, ()), left+(0,), 3), left+(0, 1), 1)
         == pair((setup(0, app(0, p), code=l, n=n),), other(p)), "fixed gate")
    x = child = terminal
    for i in reversed(range(j)):
        x, child = layer(i, x), layer(i+1, child)
    # The old slots in G (moved into a child) and J.
    gp = left + (0, 1, 0, 0, 1, 1)
    jp = right + (0, 0, 1, 1)
    a = b = x
    paths = [()]
    for i in range(j):
        for path in paths:
            b = head(b, path+left+(0, 0, 1, 1, 1), d)
        paths = [path + field for path in paths for field in [gp, jp]]
    for path in paths:
        need(at(a, path) == terminal, "old input retained")
        a = expose(a, path)
    need(a == layer(0, child) and b == child, "two common inputs")
    stats["squares"] += 1
    stats["terminal_copies"] += len(paths)


if __name__ == "__main__":
    exhaustive()
    for d, j in [(1, 1), (2, 2), (3, 2), (1, 3)]:
        literal(d, j)
    stats["individual_beta_steps"] = prev["counts"]["beta"]
    print(json.dumps(stats, sort_keys=True, indent=2))
