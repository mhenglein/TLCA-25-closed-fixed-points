"""Check finite cases of the open reductions and the two-operator test."""
import json
from pathlib import Path
from itertools import product
import runpy

root = Path(__file__).resolve().parents[2]
p = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, A = (p[k] for k in ("app", "lam", "I", "K", "omega"))
redex, walk, one, need = (p[k] for k in ("redex", "walk", "one", "need"))
lift = p["old"]["lift"]
B = app(A, A)
D = lam(3, app(1, app(2, 2, 1, app(1, 0))))


def V(f, x):
    return app(D, D, f, x)


def X(g, a):
    e = lam(2, app(lift(g, 2), app(1, 1, 0)))
    return app(e, e, a)


def wrap(seq, t):
    for h in reversed(seq):
        t = app(h, t)
    return t


def pair(x, y):
    return (app(0, lift(x, 1), lift(y, 1)),)


def S(g, x):
    h = lam(2, pair(0, app(1, 1, app(lift(g, 2), 0))))
    return app(h, h, x)


def R(f, x, s):
    d = lam(2, app(lift(f, 2), app(1, 1, pair(lift(x, 2), 0))))
    return app(d, d, s)


def test():
    total = rounds = masks = periods = 0

    def run(t, *paths):
        nonlocal total
        for path in paths:
            t = one(t, path)
            total += 1
        return t

    def full(t):
        return run(t, *sorted((path for path, q in walk(t) if redex(q)),
                              key=len, reverse=True))

    f, g, x = 0, 1, 2
    need(run(V(f, x), (0, 0), (0,), ()) == app(f, V(f, app(f, x))), "V step")
    need(run(X(g, x), (0,), ()) == app(g, X(g, x)), "X step")
    s = S(g, x)
    need(run(s, (0,), ()) == pair(x, S(g, app(g, x))), "stream step")
    need(run(R(f, x, s), (0,), ()) == app(f, R(f, x, pair(x, s))), "R step")

    for digit in I, K:
        point = X(A, digit)
        t = V(A, point)
        for n in range(4):
            m = 2 * n
            need(t == wrap([A] * n, V(A, wrap([A] * m, point))), "cofinal")

            # Place a surviving X at any whole suffix of the state.
            # Replace by B any subset of the A's not inside that mark.
            for j in range(m + 1):
                pos = (1,) * (n + 1 + j)
                protected = dict(walk(t))[pos]
                need(protected == wrap([A] * (m - j), point), "marked suffix")
                sites = [u for u, q in walk(t) if q == A and u[:len(pos)] != pos]
                need(len(sites) == n + 1 + j, "exterior sites")
                for mask in product((A, B), repeat=len(sites)):
                    changes = dict(zip(sites, mask))

                    def edit(q, u=()):
                        if u in changes:
                            return changes[u]
                        if isinstance(q, int):
                            return q
                        return tuple(edit(c, u + (i,)) for i, c in enumerate(q))

                    outer, h, state = mask[:n], mask[n], mask[n+1:]
                    need(edit(t) == wrap(outer, V(h, wrap(state, protected))),
                         "mask reading")
                    masks += 1
                    # Expand both terms to the same outer depth, then compare
                    # states up to trailing A heads at the protected point.
                    for r in range(1, 5):
                        left = outer + (h,) * (r + 1)
                        right = (B,) * r + outer + (h,)
                        u = (h,) * (r + 1) + state
                        v = (h,) + state + (A,) * r
                        need(left != right or u != v, "period control")
                        periods += 1

            if n < 3:
                # V supplies two further binders and X supplies one.
                t = run(full(t), (1,) * n + (0,), (1,) * n,
                        (1,) * (n + m + 3))
                rounds += 1

    # With a nonnormal parameter, self-application can supply X = a.
    c = (X(A, app(0, 0)),)
    a = app(c, c)
    need(run(a, ()) == X(A, a), "recursive parameter")
    need(run(V(A, a), (1,)) == V(A, X(A, a)), "retained parameter")
    return dict(contractions=total, rounds=rounds, masks=masks, periods=periods)


if __name__ == "__main__":
    result = test()
    print(json.dumps(result, sort_keys=True))
    out = root / "results/stream-labels/trace.json"
    need(result == json.loads(out.read_text()), "stored result differs")
