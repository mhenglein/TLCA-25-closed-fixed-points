"""Literal endpoint printer with open stage operators. No external packages."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
probe = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, need, one, redex, I, K, omega = (
    probe[k] for k in ("app", "lam", "need", "one", "redex", "I", "K", "omega"))
lift = probe["old"]["lift"]
steps = 0


def head(t):
    global steps
    v, p = t, ()
    while not redex(v):
        need(isinstance(v, tuple) and len(v) == 2, "expected a head step")
        p += (0,)
        v = v[0]
    steps += 1
    return one(t, p)


def box(t):
    return lam(1, app(0, lift(t, 1)))


def A(i):
    return lam(2, app(1, lam(i+1, 0)))


def B(x):
    return lam(2, app(0, lift(x, 2)))


def state(i):
    return box(lam(i+1, 0))


def check(n):
    m = 2*n + 1
    addresses = [lam(m, m-1-i) for i in range(m)]

    def shift(k):
        return lam(1, app(0, *(addresses[min(i+k, m-1)] for i in range(m))))

    s, d = shift(2), shift(1)
    indices = [addresses[0]]
    for _ in range(n):
        indices.append(app(s, indices[-1]))

    # f and g stand for the actual stage operators built at E,a.
    # The free variable numbers outside all binders are 1 and 0.
    def tree(f, g, e, u):
        # Bind the repeated endpoint once outside the tree in this test.
        fs = app(lift(f, 2), 1, 0)
        gs = app(lift(g, 2), 1, 0)
        sub = app(fs, indices[n], app(0, lift(u, 2)), app(gs, indices[n]))
        for i in reversed(range(n)):
            sub = app(fs, indices[i], app(0, A(i)), app(sub, app(gs, indices[i])))
        return app(lam(2, sub), e)

    def half(f, g, v):
        body = tree(lift(f, 2), lift(g, 2), lift(app(v, v), 2), app(1, 1, 0))
        return lam(2, B(body))

    # Under the two binders of V the expression v has index 1.
    h = half(3, 2, 1)
    choices = []
    for i in range(n):
        choices.extend((lam(2, A(i)), lam(2, app(1, 1, state(i)))))
    choices.append(lam(2, A(0)))
    v = lam(2, app(0, *choices, h, 0))
    e = app(v, v)
    h = half(1, 0, v)

    def unfold(t):
        u = app(h, h, t)
        w = head(u)
        need(w[1] == t, "state pending")
        y = head(w)
        need(y == B(tree(1, 0, e, u)), "identical printed state")
        return y

    for i, r in enumerate(indices):
        for b, address in enumerate([r, app(d, r)]):
            term = app(e, address)
            k = min(2*i+b, m-1)
            expected = A(i) if k % 2 == 0 and i < n else A(0)
            if k % 2 == 1:
                expected = app(h, h, state(i))
            for _ in range(100):
                if term == expected:
                    break
                need(term[1] == address, "address changed before dispatch")
                term = head(term)
            need(term == expected, "branch")
            if k % 2 == 1:
                unfold(state(i))
    for t in (I, K, omega, box(omega), box(2)):
        unfold(t)


def main():
    counts = []
    for n in (1, 2, 3):
        start = steps
        check(n)
        counts.append(steps-start)
    print(json.dumps(dict(steps=steps, by_arity=counts, addresses=18,
                          state_unfoldings=21), sort_keys=True))


if __name__ == "__main__":
    main()
