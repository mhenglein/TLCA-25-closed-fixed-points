"""Check complete developments on shared de Bruijn syntax. No search cutoff for equality."""
from functools import cache
import json
from pathlib import Path
import runpy
import sys

sys.setrecursionlimit(16000)
root = Path(__file__).resolve().parents[2]
ctl = runpy.run_path(str(root / "experiments/fixed-descent/control.py"))
check = ctl["check"]
nodes = []


@cache
def node(*args):
    nodes.append(args)
    return len(nodes) - 1


def var(n):
    return node("v", n)


def app(u, v):
    return node("a", u, v)


def lam(b):
    return node("l", b)


@cache
def lift(t, n, k=0):
    match nodes[t]:
        case "v", j:
            return var(j + n) if j >= k else t
        case "l", b:
            return lam(lift(b, n, k + 1))
        case "a", u, v:
            return app(lift(u, n, k), lift(v, n, k))


@cache
def subst(t, a, k=0):
    match nodes[t]:
        case "v", j:
            return lift(a, k) if j == k else var(j - int(j > k))
        case "l", b:
            return lam(subst(b, a, k + 1))
        case "a", u, v:
            return app(subst(u, a, k), subst(v, a, k))


@cache
def dev(t):
    match nodes[t]:
        case "v", _:
            return t
        case "l", b:
            return lam(dev(b))
        case "a", u, v:
            return (subst(dev(nodes[u][1]), dev(v)) if nodes[u][0] == "l"
                    else app(dev(u), dev(v)))


@cache
def count(t, a):
    return int(t == a) + (0 if nodes[t][0] == "v" else
                          sum(count(c, a) for c in nodes[t][1:]))


def tree(t):
    tag, *cs = nodes[t]
    return cs[0] if tag == "v" else tuple(tree(c) for c in cs)


def power(f, n, x):
    for _ in range(n):
        x = f(x)
    return x


z, r = var(0), var(1)
delta = lam(app(z, z))
omega = app(delta, delta)
mark = app(omega, lam(z))


def terms(s, width):
    def j(x):
        return power(lambda u: app(u, x), width, omega)

    rr = app(r, r)
    d = lam(lam(power(lambda x: app(rr, j(x)), s - 1, app(rr, z))))
    h = app(d, d)

    def f(x):
        return app(h, j(x))

    b = lam(power(f, s - 1, app(h, z)))

    def layer(x):
        return app(b, j(x))

    p = lam(lam(f(app(rr, z))))
    w = app(app(p, p), mark)
    return f, layer, p, w


def check_case(s, width, limit):
    f, layer, p, w = terms(s, width)
    first = tree(f(z))
    head = ctl["named_step"]
    check(head(head(first, (0,)), ()) == tree(power(f, s, z)))
    check(head(head(tree(w), (0,)), ()) == tree(f(w)))
    x, y = f(z), w
    rows = []
    for i in range(limit + 1):
        if i:
            q = s ** (i - 1)
            a = power(layer, q, z)
            pt = lam(lam(power(layer, q, app(app(r, r), z))))
            pending = app(lam(power(layer, q, app(app(pt, pt), z))), mark)
            check(x == a and y == power(layer, (i - 1) * q, pending))
            check(count(x, mark) == 0)
        else:
            q = 1
        # For the open count use a stationary rigid marker at every free name.
        holes = count(subst(x, mark), mark)
        check(holes == width ** q)
        preserved = count(y, mark)
        check(preserved == width ** (max(0, i - 1) * q))
        rows.append([i, holes, preserved])
        if i < limit:
            check(dev(subst(x, mark)) == subst(dev(x), mark))
            x, y = dev(x), dev(y)
    return dict(branch=s, width=width, rounds=rows)


def check_all():
    return [check_case(*case) for case in ((2, 2, 6), (3, 2, 5), (4, 3, 4), (3, 1, 4))]


if __name__ == "__main__":
    result = check_all()
    check(result == json.loads((root / "results/periodic-retraction/trace.json").read_text()))
    print("PASS", sum(len(case["rounds"]) for case in result), "development pairs")
