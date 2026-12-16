"""Local beta checks for two tests of a power. No search for inequivalence."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
p = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, need, one, walk, redex, head, code, replay = (
    p[k] for k in ("app", "lam", "need", "one", "walk", "redex", "head", "code", "replay"))
I, K, J, omega, bits = (p[k] for k in ("I", "K", "J", "omega", "bits"))
lift = p["old"]["lift"]
flip = lam(3, app(0, 1, 2))


def pair(x, y):
    return (app(0, lift(x, 1), lift(y, 1)),)


def sites(t):
    return [pos for pos, u in walk(t) if redex(u)]


def unary():
    D = lam(3, app(1, J, app(2, 2, 1, 0)))
    P = app(omega, K)
    need(not sites(D), "unary half")
    n = 0
    for g in (I, K, omega, app(K, omega), flip):
        q = code(g)
        need(not sites(q), "normal code")
        for a in (0, omega, P):
            w = app(D, D, q, a)
            r = head(w, 3)
            need(r == app(q, J, w), "unary call")
            r, _ = replay(one(r, (0,)), g, (0,))
            need(r == app(g, w), "unary literal restart")
            n += 1
    for j in range(9):
        e = [flip]*j
        u, v = app(omega, *e), app(P, *e)
        need(u != v and head(u, 1) == u and head(v, 1) == v, "spines")
    return n


def simultaneous(h, M, outputs):
    q = code(M)
    xs = (I,)*h
    call = app(2, *xs, 2, 1)
    D = lam(3, app(1, J, *(app(call, s) for s in bits), 0))
    N = lam(h, D)
    need(not sites(D) and not sites(N) and not sites(q), "tuple normal")
    X = tuple(app(N, *xs, N, q, s) for s in bits)
    for j, t in enumerate(X):
        for k in range(h, 0, -1):
            r = sites(t)
            need(len(r) == 1, "unexpected redex in delay")
            t = one(t, r[0])
            need(t == app(lam(k-1, D), *xs[:k-1], N, q, bits[j]), "delay")
        t = head(t, 3)
        need(t == app(q, J, *X, bits[j]), "tuple calls")
        pos = (0, 0, 0)
        t, _ = replay(one(t, pos), M, pos)
        need(t == app(M, *X, bits[j]), "tuple literal restart")
        need(head(t, 5) == outputs(*X)[j], "tuple selection")
    return 2

def latent():
    # V=λp.p (λu v w.I) s. Apply at free r and at printed pairs.
    V = (app(0, lam(3, I), 1),)
    flip_index = (app(0, flip),)
    n = 0
    for u in (I, K, app(omega, K)):
        for v in (I, omega, flip):
            t = pair(u, v)
            for j in range(6):
                need(head(app(V, t), 5+j) == I, "printed pair erasure")
                need(head(app(V, app(flip_index, t)), 9+j) == I, "exchange erasure")
                t = app(I, t)
                n += 2
    # Renew the stage with a free Q as the last operand of w.
    # V r is reduced under the recursive binders and still uses s.
    half = lam(2, app(0, app(1, 1, 0)))
    Y = app(half, half)
    W = lam(4, app(3, 2, app(lift(V, 4), 2), 5))
    ctr = 0
    for r in (pair(I, K), pair(omega, app(omega, K))):
        start = app(Y, W, r, K, I)
        prefix = (0, 0, 0, 1) + (0,)*4 + (0, 1)
        start = one(start, prefix)
        B = lam(4, app(3, 2, app(2, lam(3, I), 4), 5))
        need(start == app(Y, B, r, K, I), "fresh index")
        t = start
        for _ in range(5):
            t = head(t, 6)
            need(t == app(Y, B, r, app(r, lam(3, I), 0), 1), "renewal")
            ctr += 1
    return {"pair_erasures": n, "renewed_states": ctr}


def main():
    programs = [
        (flip, lambda x, y: (y, x)),
        (lam(2, pair(app(1, 0), app(omega, 1))),
         lambda x, y: (app(x, y), app(omega, x))),
    ]
    checks = sum(simultaneous(h, m, f) for h in range(17) for m, f in programs)
    print(json.dumps({"unary_restarts": unary(), "delays": [0, 16],
                      "coordinate_restarts": checks, **latent()}, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
