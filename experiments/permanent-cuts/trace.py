"""Finite beta checks for the permanent-application note. No random input."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
pr = runpy.run_path(str(root/"experiments/regular-separation/probe.py"))
app, lam, walk, redex, one, need = (pr[n] for n in
    ("app", "lam", "walk", "redex", "one", "need"))
O, I, K = (pr[n] for n in ("omega", "I", "K"))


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


def cycles(run):
    # Y0(x) = Y1(K,x) (Y0(x)), Y1(y,w) = Y0(w)
    # Also test the variant with the extra operand omitted.
    c0, c1 = K, lam(2, 0)
    cases = 0
    for extra in (False, True):
        rhs = app(3, 3, c1, K, 1, 0)
        if extra:
            rhs = app(rhs, app(3, 3, c0, 1, 0))
        row0 = lam(2, rhs)
        row1 = lam(3, app(4, 4, c0, 1, 0))
        d = lam(2, app(0, row0, row1))
        for x, t in product((O, I, 0, app(0, 1)), (O, I, K, app(I, O))):
            start = app(d, d, c0, x, t)
            nxt = app(d, d, c1, K, x, t)
            for call, steps, end in ((start, 6, app(nxt, start) if extra else nxt),
                                     (nxt, 7, start)):
                for k in range(steps):
                    q = run.head(call, k)
                    need(q[1] == t, "lost final tag")
                    need(len(run.head(q[0], steps-k-1)) == 1, "pending binder")
                need(run.head(call, steps) == end, "changed state or row")
            stack = []
            for k in range(4):
                if extra:
                    stack.append(start)
                want = app(start, *stack)
                need(run.head(start, (k+1)*13) == want, "extra operands")
            cases += 1
    return cases


def spines(run):
    d = lam(2, app(O, app(1, 1, 0)))
    b = lam(2, app(1, 1, 0))
    samples = 0
    for wrapped in (False, True):
        def state(p):
            return app(b, b, p) if wrapped else p

        w = lam(2, app(d, d, state(app(1, 1, 0))))
        for t in (O, I, app(I, K)):
            tag = lam(1, t)
            a = app(w, w, tag)
            q = app(d, d, state(a))
            expected = q
            term = run.head(a, 2)
            for n in range(8):
                need(term == expected, "spine")
                # Resume on the right, since Omega stutters on the left.
                pos = (1,)*n
                term = run.step(run.step(term, pos+(0,)), pos)
                expected = app(O, expected)
                if wrapped:
                    need(run.head(state(a), 2*n) == state(a), "loop")
                samples += 1
    return samples

def histories():
    def compose(a, b):
        return tuple(a[x] for x in b)

    def periodic(f):
        power = tuple(range(len(f)))
        out = {}
        for k in range(1, len(f)+1):
            power = compose(f, power)
            for x, y in enumerate(power):
                if x == y:
                    out.setdefault(x, k)
        return out

    count, shifted = 0, 0
    for m, n in product(range(1, 4), repeat=2):
        for a, rho in product(product(range(n), repeat=m), product(range(m), repeat=n)):
            f, g = compose(rho, a), compose(a, rho)
            left, right = periodic(f), periodic(g)
            need({a[x]: p for x, p in left.items()} == right, "periods")
            need(len(left) == len(right), "bijective at periodic points")
            for x in left:
                need(rho[a[x]] == f[x], "history inverse")
                shifted += int(rho[a[x]] != x)
            count += 1
    return count, shifted


def slots():
    # Initial input positions 0..k-1, the others are background positions.
    # -1 means newly created. Every partial source map is included.
    total = 0
    longest = 0
    for n in range(1, 7):
        for k in range(1, n+1):
            for sources in product(range(-1, n), repeat=n-k):
                live = set(range(k))
                rounds = 0
                while live and rounds < n:
                    live = {i for i, s in enumerate(sources, k) if s in live}
                    rounds += 1
                need(not live, "input reached cycle")
                total += 1
                longest = max(longest, rounds)
    return total, longest


def check():
    run = Trace()
    rotations, shifted = histories()
    maps, longest = slots()
    return {"cycles": cycles(run), "spine_samples": spines(run),
            "contractions": run.steps, "map_pairs": rotations,
            "nontrivial_history_shifts": shifted, "slot_graphs": maps,
            "max_slot_rounds": longest}


if __name__ == "__main__":
    answer = check()
    print(json.dumps(answer, sort_keys=True))
    need(answer == json.loads((root/"results/permanent-cuts/trace.json").read_text()),
         "changed result")
