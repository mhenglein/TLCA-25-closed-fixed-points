"""Finite controls for cyclic quotients. Each contraction is replayed on names."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
base = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O, check, one, code, head, redex, walk, A = (
    base[k] for k in ("app", "lam", "I", "K", "omega", "need", "one", "code",
                      "head", "redex", "walk", "decode"))
subst = base["old"]["subst"]
lift = base["old"]["lift"]


def rotation(m):
    return (app(0, lam(m + 1, app(0, *range(m-1, 0, -1), m))),)


def control(m, decoded):
    g = rotation(m)
    c = app(1, code(g), 0) if decoded else app(1, 0)
    return lam(3, app(2, 2, 1, c)), A if decoded else g


def rotate(word, j):
    return word[j:] + word[:j]


def tuple_of(word):
    return (app(0, *(lift(u, 1) for u in word)),)


def expose(t):
    """Head reduction under binders. Stop at the first variable head."""
    for i in range(100):
        u, p = t, ()
        while isinstance(u, tuple) and not redex(u):
            p += (0,)
            u = u[0]
        if isinstance(u, int):
            return t, i
        t = one(t, p)
    raise AssertionError("UNKNOWN at exposure cap")


def states(m, decoded, depth):
    g = rotation(m)
    step = app(A, code(g)) if decoded else g
    fields = list(range(m))
    start = app(step, app(step, tuple_of(fields)))
    end = tuple_of(rotate(fields, 2 % m))
    frontier, seen = {start}, {start}
    edges = under = bound = 0
    for i in range(depth + 1):
        nxt = set()
        for t in frontier:
            state, steps = expose(t)
            check(state == end, "wrapped or displaced field")
            bound = max(bound, steps)
            if i == depth:
                continue
            for path, part in walk(t):
                if redex(part):
                    edges += 1
                    u = t
                    inside = False
                    for j in path:
                        inside |= len(u) == 1
                        u = u[j]
                    under += inside
                    nxt.add(one(t, path))
        frontier = nxt - seen
        seen |= nxt
    return [len(seen), edges, under, bound]


def dev(t):
    if isinstance(t, int):
        return t
    if redex(t):
        return subst(dev(t[0][0]), dev(t[1]))
    return tuple(dev(c) for c in t)


def round_checked(t):
    target = dev(t)
    paths = [p for p, part in walk(t) if redex(part)]
    for p in sorted(paths, key=len, reverse=True):
        t = one(t, p)
    check(t == target, "full development disagrees with named replay")
    return t, len(paths)


def guarded(t, depth=0):
    if isinstance(t, int):
        check(t <= depth, "unexpected free input")
        return app(depth, depth) if t == depth else t
    if len(t) == 1:
        return (guarded(t[0], depth + 1),)
    return app(depth + 1, guarded(t[0], depth), guarded(t[1], depth))


def half(body, n, label):
    q = lam(n + 6, I)
    v = lam(2, guarded(body))
    return (app(0, q, label, *([I] * n), v, I, 0),)


def clock(m, n, decoded, label, blocks):
    d, a = control(m, decoded)
    word = [0 if j % 2 == 0 else I for j in range(m)]
    body = app(d, d, a, tuple_of(word))
    b = 2*n + 11

    def j(u):
        return half(body, n, u)

    def solution(u):
        return app(j(u), j(u))

    t, z, steps = solution(label), 0, 0
    check(n + 5 > m, "arity")
    for _ in range(blocks):
        for _ in range(b):
            check(len(t) == 2, "early binder")
            t, cost = round_checked(t)
            steps += cost
            label = dev(label)
            z = dev(z)
        z = subst(z, body)
        check(t == subst(z, solution(label)), "clock boundary")
    # Edit two labels independently. Leave both unchanged until the last
    # application. The one in the trailing half is the only survivor.
    u, w = app(I, K), app(I, app(I, I))
    last = head(app(j(u), j(w)), b - 1)
    check(last[1] == j(w) and redex(last), "pending operator")
    changed, cost = round_checked(last)
    check(changed == subst(body, solution(dev(w))), "late label")
    check(changed != subst(body, solution(dev(u))), "left label survived")
    return [steps, cost]


def periods(m):
    symmetric = partial = 0
    for word in product(range(2), repeat=m):
        stabilizer = [j for j in range(m) if rotate(word, j) == word]
        for j in stabilizer:
            check(all(word[k*j % m] == word[0] for k in range(m)), "orbit")
        if len(stabilizer) > 1:
            symmetric += 1
            partial += len(set(word)) > 1
    if m in (2, 3, 5):
        check(partial == 0, "prime tie")
    if m == 4:
        check(partial == 2, "alternation")
    return [symmetric, partial]


def tests():
    return dict(states=[states(m, flag, 4) for m in range(2, 5)
                        for flag in [False, True]],
                periods=[periods(m) for m in range(2, 7)],
                clocks=[clock(m, n, flag, t, 1) for m in range(2, 5)
                        for n, t in enumerate((I, app(I, K), O))
                        for flag in [False, True]],
                double=clock(2, 0, False, K, 2))


if __name__ == "__main__":
    result = tests()
    check(result == json.loads((root/"results/cyclic-quotients/trace.json").read_text()),
          "output changed")
    print("PASS", result)
