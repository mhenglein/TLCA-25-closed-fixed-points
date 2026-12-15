"""Finite beta checks for the erasing-observations note. No random input."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
pr = runpy.run_path(str(root/"experiments/regular-separation/probe.py"))
app, lam, redex, one, need = (pr[n] for n in
    ("app", "lam", "redex", "one", "need"))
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

    def until(self, t, u, bound=32):
        for n in range(bound + 1):
            if t == u:
                return n
            if n != bound:
                t = self.head(t, 1)
        raise AssertionError("target was not on the head path")


def lambda_tests(run):
    d = lam(2, app(1, 1, 0))
    z = app(d, d)
    p = lam(2, app(1, 1, app(z, 0)))
    f = lam(2, app(z, app(0, 1)))
    # One unrolling of Q. Q(Z v)=Q(v) includes open v.
    def q(v):
        return app(p, p, v)
    count = 0
    for x in (0, I, K, O, app(O, 0)):
        name = lam(1, I)
        for i in range(9):
            # H_i(F x) reaches H_{i-1}(x) up to one Q update,
            # with the sentinel at i=0 returning Q(I).
            left = q(app(f, x, name))
            for path in ((1, 0), (1,), (1, 1)):
                left = run.step(left, path)
            old = I if not i else app(x, previous)
            right = run.head(q(old), 2)
            need(left == right == q(app(z, old)), "state shift")
            count += 1
            name, previous = lam(1, app(0, name)), name
    # λd u n.Z(n(d d u)). The label is kept until the binder.
    seed = lam(3, app(z, app(0, app(2, 2, 1))))
    for t in (I, K, O, app(O, K)):
        y = app(seed, seed, t)
        run.until(y, lam(1, app(z, app(0, y))))
        run.until(app(f, y), lam(1, app(z, app(0, y))))
    return count


def boolean_tests():
    # For each dependency graph compare iteration of sets of live fields
    # with transitive closure. Initial live sets absorb the predecessors
    # of live vertices, since replacing a free z cannot undo erasure.
    graphs = starts = tests = rejected = 0
    largest = []
    for m in range(4):
        space = range(1 << m)
        depth = 0
        for rows in product(space, repeat=m):
            graphs += 1
            def back(s):
                return sum(1 << i for i,w in enumerate(rows) if w & s)
            # Positive transitive closure computed by vertex elimination.
            reach = list(rows)
            for k in range(m):
                for i in range(m):
                    if (reach[i] >> k) & 1:
                        reach[i] |= reach[k]
            for s in space:
                if back(s) & ~s:
                    rejected += 1
                    continue
                starts += 1
                history = [s]
                while True:
                    u = back(history[-1])
                    if u == history[-1]:
                        break
                    need(not (u & ~history[-1]), "support grew")
                    history.append(u)
                depth = max(depth, len(history)-1)
                cycle = sum(1 << i for i,r in enumerate(reach) if r & (1 << i) & s)
                live = sum(1 << i for i,r in enumerate(reach) if r & cycle)
                need(len(history) <= m+1 and u == live, "stabilization")
                for obs in space:
                    need(bool(obs & u) == any((obs >> i)&1 and reach[i] & cycle
                                              for i in range(m)), "observer")
                    tests += 1
        need(depth == m, "longest chain")
        largest.append(depth)
    return {"graphs": graphs, "initial_sets": starts, "incompatible": rejected,
            "observers": tests, "maximum_loss_steps": largest}


def check():
    run = Trace()
    count = lambda_tests(run)
    return {"contractions": run.steps, "shift_joins": count,
            "fixed_unfoldings": 4, "supports": boolean_tests()}


if __name__ == "__main__":
    answer = check()
    print(json.dumps(answer, sort_keys=True))
    need(answer == json.loads((root/"results/erasing-observations/trace.json").read_text()),
         "changed result")
