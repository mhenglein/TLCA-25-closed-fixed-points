"""Syntactic and word checks for the hidden-shift examples."""
from itertools import product
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
tools = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, one, walk, redex, need = (tools[n] for n in
    ("app", "lam", "one", "walk", "redex", "need"))
O, I, K, J = (tools[n] for n in ("omega", "I", "K", "J"))
lift = tools["old"]["lift"]


def word(letters, x):
    for t in reversed(letters):
        x = app(t, x)
    return x


def half(letters):
    return lam(2, app(1, 1, word([lift(t, 2) for t in letters], 0)))


def cell(a, b, prefix):
    return lam(1, app(lift(half(a), 1), lift(half(b), 1),
                      word([lift(t, 1) for t in prefix], 0)))


def pair(a, b):
    return lam(1, app(0, lift(a, 1), lift(b, 1)))


def exposed(a, n, k):
    return app(O, pair(cell([a], [a], [a]*n), k))


def W(n, k):
    return lam(2, exposed(app(1, 1, 0), n, lift(k, 2)))


class Run:
    def __init__(self):
        self.steps = 0
        self.rounds = 0

    def step(self, t, *path):
        self.steps += 1
        return one(t, path)

    def full(self, t):
        self.rounds += 1
        paths = [p for p, u in walk(t) if redex(u)]
        for p in sorted(paths, key=len, reverse=True):
            t = self.step(t, *p)
        return t

    def update(self, t):
        return self.step(self.step(t, 0, 0), 0)


def checks():
    run = Run()
    alphabet = [O, app(O, I)]
    # Mixed letters and nonempty prefixes. After one update the two
    # halves coincide, and the former left letter is prepended.
    for a, b in product(alphabet, repeat=2):
        for n in range(4):
            p = [app(O, K)]*n
            need(run.update(cell([a], [b], p)) == cell([b], [b], [a]+p),
                 "mixed update")
    shifts = []
    for i in (1, 2, 3, 4):
        for m in range(i):
            a = [O]*i
            s = cell(a, a, [O]*m)
            for n in range(1, 9):
                h = lam(2, app(1, word([O]*n, 0)))
                image = run.step(run.step(app(h, s)), 0)
                t = s
                found = []
                for j in range(9):
                    if t == image:
                        found.append(j)
                    if j < 8:
                        t = run.update(t)
                need(found == ([] if n % i else [n//i]), "shift count")
                if m == 0 and n == 2:
                    shifts.append(found)
    # A complete development of W_p W_q tag, including both halves.
    for p, q, t in product(range(3), range(3), (I, K, J)):
        tag = app(O, t)
        source = app(W(p, K), W(q, J), tag)
        out = run.full(source)
        # With the tag still pending, the p cell is at the last
        # argument of the exposed outer O, inside the pair.
        inside = (0, 0, 1, 0, 0, 1, 0)
        out = run.step(out, *inside)
        out = run.step(out)
        # In copies of the inner W_q its cell also has a pending binder.
        # Finish those only, leaving all freshly created stages intact.
        young = run.full(W(q, J))
        need(run.step(young, 0, 0, 1, 0, 0, 1, 0) == W(q+1, J),
             "pending W")
        positions = [r for r, x in walk(out) if x == young]
        need(len(positions) == 2*(2+p+1), "copy count")
        for r in positions:
            out = run.step(out, *r, 0, 0, 1, 0, 0, 1, 0)
        nxt = app(W(q+1, J), W(q+1, J), tag)
        need(out == exposed(nxt, p+1, K), "complete development")
    return [run.steps, run.rounds, shifts]


def words():
    # Meet by advancing the two states independently. Compare with the
    # direct predicate, including periodicity with several appended pairs.
    total = ok = 0
    for v in (0, 1):
        for length in range(5):
            for prefix in product(range(2), repeat=length):
                for size in (2, 4, 6):
                    for tail in product(range(2), repeat=size):
                        left = {(v,)*i + prefix for i in range(9)}
                        right = {(v,)*j + prefix + tail for j in range(9)}
                        criterion = all(z == v for z in prefix+tail)
                        need(bool(left & right) == criterion, "word test")
                        total += 1
                        ok += int(criterion)
    return [total, ok]


def check():
    return {"syntax": checks(), "words": words()}


if __name__ == "__main__":
    answer = check()
    print(json.dumps(answer, sort_keys=True))
    need(answer == json.loads((root/"results/proof-alignment/trace.json").read_text()),
         "changed result")
