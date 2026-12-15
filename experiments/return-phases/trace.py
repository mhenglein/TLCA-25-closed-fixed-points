"""Finite beta checks for the return-phases note. No random input."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
pr = runpy.run_path(str(root/"experiments/regular-separation/probe.py"))
app, lam, walk, redex, one, need = (pr[n] for n in
    ("app", "lam", "walk", "redex", "one", "need"))
O, I, K = (pr[n] for n in ("omega", "I", "K"))
lift = pr["old"]["lift"]


class Trace:
    def __init__(self):
        self.steps = 0

    def step(self, t, path):
        self.steps += 1
        return one(t, path)

    def head(self, t, n):
        for _ in range(n):
            q, path = t, ()
            while not redex(q):
                need(isinstance(q, tuple) and len(q) == 2, "no head step")
                path, q = path+(0,), q[0]
            t = self.step(t, path)
        return t

    def until(self, t, u, bound=32):
        for n in range(bound + 1):
            if t == u:
                return n
            if n != bound:
                t = self.head(t, 1)
        raise AssertionError("target was not on the head path")


A = lam(1, app(0, I))
L = lam(6, app(4, I))
a, b = I, K


def pack(t, u):
    return lam(1, app(0, lift(t, 1), lift(u, 1)))


def quote(e):
    return lam(1, app(0, lift(e, 1), lift(e, 1), 0))


def half(q, t):
    return lam(1, app(0, L, lift(q, 1), lift(t, 1), app(0, 0)))


def templates(e):
    q = quote(lift(e, 3))
    f, g = half(q, a), half(q, b)
    c = lam(3, app(0, app(2, f, f), 1))
    h = lam(3, app(0, app(1, g, g), app(2, 2, 1)))
    d = lam(3, app(2, 2, 1, app(1, lift(c, 3), 0)))
    return c, h, d


_, he, de = templates(2)
E = lam(3, app(1, de, de, A, pack(0, app(1, he, he, I))))
Q = quote(E)
Q2 = lam(1, app(0, I, E, E, 0))
c, H, D = templates(E)
T = app(H, H, I)
F = app(E, E, I)


def bare(t, q=Q):
    p = half(q, t)
    return app(p, p)


ua, ub = bare(a), bare(b)


def orbit(s):
    return app(D, D, A, s)


def phases(run):
    need(Q != Q2, "different codes")
    for t in [E, Q, Q2, D, H, c, A, L, half(Q, a), half(Q, b)]:
        need(all(not redex(v) for _, v in walk(t)), "expected normal template")
    need(run.head(app(Q, I), 2) == F, "first code")
    need(run.head(app(Q2, I), 3) == F, "second code")
    # Check a literal unfolding of the two mixed halves, including
    # arbitrary labels and one label containing a whole nested mark.
    tests = 0
    for q in [Q, Q2]:
        for t in [a, b, O, 0, app(O, ub)]:
            for u in [b, O, 1, ua]:
                call = app(half(q, t), half(q, u))
                result = run.head(call, 8)
                need(result == app(q, I, bare(u, q)), "mixed call")
                run.until(result, app(F, bare(u, q)))
                tests += 1

    for w in [0, O, ua, ub]:
        # Expose just the two identity guards after E E I w.
        r = run.head(app(F, w), 4)
        need(run.step(r, (1, 0, 1, 0, 0)) == orbit(pack(w, T)), "literal F")
    s = pack(ub, T)
    node = run.head(orbit(s), 3)
    need(node == orbit(app(A, c, s)), "outer round")
    g = run.head(node[1], 3)
    need(run.step(g, (0, 0, 1, 0)) == pack(ua, s), "prepend")
    tail = run.head(T, 2)
    need(run.step(tail, (0, 0, 1, 0)) == pack(ub, T), "tail equation")
    # Thus B(U_a) unfolds its tail, and P(B(U_b)) advances its state,
    # to the same P(pair(U_a,pair(U_b,T))).
    right = run.step(orbit(pack(ua, tail)), (1, 0, 1, 0, 0, 1, 0))
    left = run.step(orbit(g), (1, 0, 0, 1, 0))
    need(left == right == orbit(pack(ua, s)), "finite collision")
    return tests


def readers(run):
    # Keep the actual decoder computations around a fresh input.
    # Reading any earlier field of a deeper state yields U_a.
    tail, data, mismatch = lam(2, 0), [], 0
    state = pack(0, T)
    for n in range(9):
        cur = state
        for _ in range(n):
            run.until(app(cur, K), ua, 120)
            mismatch += 1
            cur = app(cur, tail)
        data.append(run.until(app(cur, K), 0, 120))
        state = app(A, c, state)
    return data, mismatch


def check():
    run = Trace()
    mixed = phases(run)
    lengths, defeats = readers(run)
    return {"mixed_calls": mixed, "read_lengths": lengths,
            "earlier_fields": defeats, "contractions": run.steps}


if __name__ == "__main__":
    answer = check()
    print(json.dumps(answer, sort_keys=True))
    need(answer == json.loads((root/"results/return-phases/trace.json").read_text()),
         "changed result")
