"""Small open and closed replay checks in pure beta, no search cutoff claims."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
p = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O = (p[k] for k in ("app", "lam", "I", "K", "omega"))
one, walk, redex, need = (p[k] for k in ("one", "walk", "redex", "need"))
lift = p["old"]["lift"]
L = lam(2, 0)
E = lam(2, app(O, app(1, 1, 0)))


def X(y):
    return app(E, E, y)


def pair(x, y):
    return (app(0, lift(x, 1), lift(y, 1)),)


def inner(t, path):
    for i in path:
        t = t[i]
    return t


def tests():
    count = pending = 0

    def run(t, *steps):
        nonlocal count
        for path in steps:
            t = one(t, path)
            count += 1
        return t

    def head(t, n, prefix=(), tag=None):
        nonlocal pending
        for _ in range(n):
            a, pos = inner(t, prefix), prefix
            if tag is not None:
                need(a[1] == tag, "payload no longer pending")
                pending += 1
            while not redex(a):
                need(isinstance(a, tuple) and len(a) == 2, "stuck")
                a, pos = a[0], pos + (0,)
            t = run(t, pos)
        return t

    # Two rows with one state, a root alias, and a nested call inside
    # the argument of the outermost call. State and label are independent.
    def call(v, c, s, t):
        return app(v, v, c, s, t)

    def arms(v, s, t):
        y = call(v, L, s, t)
        z = call(v, K, app(K, s, y), t)
        return y, app(O, z)

    d1, d2 = (lam(2, arm) for arm in arms(3, 1, 0))
    v = lam(2, app(0, d1, d2))
    for label in (K, L, O, app(I, K)):
        tag = (label,)
        for s in (0, I, app(0, 1), X(I)):
            y, z = arms(v, s, tag)
            a = call(v, K, s, tag)
            need(head(a, 6, tag=tag) == y, "alias")
            need(head(y, 6, tag=tag) == z, "nested")
            need(head(z, 2, (1, 0, 1)) == app(O, a), "changed state")
            need(head(X(s), 2) == app(O, X(s)), "open anchor")

    # A dependency hidden by another field until the first freeze.
    # The original fields are Omega s and Omega (Omega s).
    # The displayed output terms are Omega s and [0]([0](s)).
    z = (app(O, 0),)
    for u in (0, O, I, K):
        before = app(u, app(u, 0))
        need(head(app((lift(before, 1, 1),), 0), 1) == before, "binder")
        after = app(z, app(z, u))
        need(head(after, 1) == app(O, app(z, u)), "inner use lost")
        need(head(after, 1, (1,)) == app(z, app(O, u)), "argument")
        need(run(after, (), (1,)) == app(O, app(O, u)), "second freeze")

    # H = lambda z t. t (Omega (z K)) (z L (z K)).
    # Auxiliary k reduces to lambda x.k. Absorb its operand after projection.
    h = lam(2, app(0, app(O, app(1, K)), app(1, L, app(1, K))))
    r = lam(2, app(1, 1))
    k = app(r, r)
    for a in (I, K, O, X(K)):
        x = X(a)
        q = pair(x, k)
        body = run(app(h, q), ())
        body = head(body, 3, (0, 0, 1, 1))
        body = head(body, 3, (0, 1, 0))
        need(body == pair(app(O, x), app(k, app(q, K))), "two projections")
        need(head(body, 2, (0, 1)) == head(q, 2, (0, 0, 1)), "fixed pair")

    # Cofinal templates on normal toy packets. Scan all literal suffixes,
    # including inside binders. This is syntactic matching only.
    d = lam(3, app(2, 2, 1, app(0, I)))
    sites = 0
    for b in (K, L):
        x = X(app(d, d, I, b))
        suffixes = [x]
        t = x
        for m in range(7):
            hits = [p for p, u in walk(t) if u in suffixes]
            need(hits == [(1,) * j for j in range(m + 1)], "addresses")
            sites += len(hits)
            if m < 6:
                t = head(t, 2, (1,) * m)
                need(t == app(O, suffixes[-1]), "new layer")
                suffixes.append(t)

    j = lam(2, app(1, 1, 0))
    u = app(j, j, I)
    w = app(j, j, u)
    need(head(w, 2) == w and head(u, 2) == u, "boundary control")
    # Nested label test for Section 5. Literal P x N = lambda z.z x.
    # V(t) V(t) may occur inside just the second half of an outer seed.
    # Change that inner site alone and compare complete-development times.
    decoder = lam(3, app(0, 2))

    def half(t):
        return lam(3, app(0, app(2, 2, t, decoder, I)))

    def seed(a, b):
        return app(half(a), half(b))

    def levels(t):
        depth = 0
        while isinstance(t, tuple) and len(t) == 1:
            body = t[0]
            if not isinstance(body, tuple) or len(body) != 2 or body[0] != 0:
                break
            t = body[1]
            depth += 1
        return depth

    profiles = []
    buried = seed(I, I)
    for label in (buried, lam(2, app(0, O)), O, I):
        t = app(seed(K, label), L, decoder, I)
        if label == buried:
            need(sum(q == buried for _, q in walk(t)) == 1, "buried seed")
        profile = [levels(t)]
        for _ in range(12):
            paths = sorted((p for p, u in walk(t) if redex(u)),
                           key=len, reverse=True)
            t = run(t, *paths)
            profile.append(levels(t))
        profiles.append(profile)
    need(all(v == profiles[0] for v in profiles), "label-dependent depth")
    need(profiles[0][-1] >= 2, "no exposed depth")

    return dict(checked_steps=count, pending_stops=pending, suffix_sites=sites,
                nested_label_profiles=len(profiles), depths=profiles[0])


if __name__ == "__main__":
    results = tests()
    print(json.dumps(results, sort_keys=True))
    output = root / "results/paired-feedback/trace.json"
    need(results == json.loads(output.read_text()), "stored result differs")
