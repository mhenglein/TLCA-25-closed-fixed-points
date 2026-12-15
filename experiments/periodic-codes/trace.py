"""Small β traces of the open laws, permutations and unrolled guard returns."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
g = runpy.run_path(str(root / "experiments/guarded-arguments/trace.py"))
app, lam, I, K, omega, lift, pair, free, need = (
    g[k] for k in ("app", "lam", "I", "K", "omega", "lift", "pair", "free", "need"))
pi = lam(2, 0)


def operators(label):
    d = lam(2, app(1, 1, label(app(1, 1, label(app(1, 1, 0))))))
    h = app(d, d)
    return h, lambda x: app(h, label(x)), lambda x: label(app(h, x))


def check():
    total = 0

    def run(t, n, prefix=()):
        nonlocal total
        for _ in range(n):
            w, path = t, prefix
            for i in prefix:
                w = w[i]
            while not g["redex"](w):
                need(isinstance(w, tuple) and len(w) == 2, "no head step")
                w, path = w[0], path + (0,)
            t = g["one"](t, path)
            total += 1
        return t

    laws = 0
    for label in (g["label"], lambda x: pair(I, x)):
        h, f, k = operators(label)
        need(free(h) == set() and free(f(0)) == {0}, "operator scope")
        need(run(app(h, 0), 2) == f(f(app(h, 0))), "H")
        need(run(f(0), 2) == f(f(f(0))), "F")
        need(label(run(app(h, 0), 2)) == k(k(k(0))), "K")
        laws += 3

    # The remaining traces use the small pairing label, not the infinite list.
    rows = (lam(3, f(app(1, 2, 1, 0))), lam(3, f(app(1, 1, 2, 0))))
    fixed = 0
    for i, a in enumerate(rows):
        for t in (0, omega, app(omega, K), app(I, I)):
            v = app(a, a, a, t)
            need(run(v, 3) == f(v), "special row")
            fixed += 1
        b = run(app(a, a), 1)
        want = f(app(1, a, 1, 0) if i == 0 else app(1, 1, a, 0))
        need(b == lam(2, want), "second rank")
        need(run(app(a, a, a), 2) == (f(app(a, a, a, 0)),), "first rank")
    need(rows[0] != rows[1], "different syntax")

    def guarded(v):
        return app(pair(K, v), pi)

    def numeral(n):
        t = 0
        for _ in range(n):
            t = app(1, t)
        return lam(2, t)

    arities, guards = [], 0
    for n in range(5):
        # Unroll the finite Bind and Apply instructions after case selection.
        # Updates include copying, erasure and a use of the half as data.
        xs = (omega, I, app(omega, K), app(I, I))[:n]

        def updates(r, args):
            if not args:
                return ()
            return (app(args[0], args[0]), I, r, app(args[-1], r))[:len(args)]

        body = app(n, n, *updates(n, tuple(reversed(range(n)))))
        plain = lam(n + 1, f(body))
        buf = guarded(f(guarded(body)))
        for _ in range(n):
            buf = guarded((buf,))
        half = (buf,)
        need(not free(half), "compiled scope")
        clean = half
        for depth in range(1, n + 2):
            clean = run(clean, 3, (0,) * depth)
        # f(x) = H (λu.u I x)
        clean = run(clean, 3, (0,) * (n + 1) + (1, 0, 1))
        need(clean == plain, "guard erasure")
        v = app(half, half, *xs)
        next_call = app(half, half, *updates(half, xs))
        b = lam(2, app(0, I, I, I, guarded(v)))
        start = app(b, b, numeral(n))
        need(run(start, 2 + 2 + n + 2) == guarded(v), "address")
        need(run(guarded(v), 3) == v, "build")
        at_zero = run(v, 1 + 4 * n)
        need(at_zero == guarded(f(guarded(next_call))), "Bind at zero")
        at_f = run(at_zero, 3)
        need(run(at_f, 3, (1, 0, 1)) == f(next_call), "Apply")
        arities.append(n)
        guards += 2 * (n + 2) + 1
    return dict(laws=laws, special_calls=fixed, arities=arities,
                guarded_returns=guards, contractions=total)


if __name__ == "__main__":
    result = check()
    print(json.dumps(result, sort_keys=True))
    out = root / "results/periodic-codes/trace.json"
    need(result == json.loads(out.read_text()), "stored result differs")
