"""Checks for quotient representatives. No search for finite lambda models."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
p = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, omega, K, I, one, walk, redex, need = (
    p[k] for k in ("app", "lam", "omega", "K", "I", "one", "walk", "redex", "need"))


def call(h, tag):
    # Shift the ambient index h across two binders.
    d = lam(2, app(h+2, app(1, 1, 0)))
    return app(d, d, lam(1, app(0, *([0]*tag))))


def probe(h, tag, j):
    return app(omega, h, call(h, tag), *([I]*j))


def expose(t, prefix):
    # Inspect the literal fields after the h layers.
    for _ in range(prefix):
        need(t[0] == 0, "head")
        t = t[1]
    args = []
    while t != omega:
        need(isinstance(t, tuple) and len(t) == 2, "missing Ω")
        args.append(t[1])
        t = t[0]
    return args[::-1]


def syntax(c):
    for tag in range(4):
        initial = call(0, tag)
        v = initial
        for i in range(8):
            for step in ((0,), ()):
                path = (1,)*i + step
                positions = [q for q, u in walk(v) if redex(u)]
                need(positions[0] == path, "leftmost step")
                c["pending_inner_steps"] += len(positions) - 1
                v = one(v, path)
                c["unfold_steps"] += 1
            need(v == app(0, initial), "stream")
            initial = v
        for m, j, r, extra in product((3, 4, 6), range(8), range(4), range(-2, 4)):
            w = probe(m-1, tag, j)
            args = [0] + [app(omega, I)]*(m-1) + [K]*max(0, extra)
            t = app(lam(m, w), *args[:m+extra])
            for _ in range(r):
                t = app(0, t)
            for k in range(m+extra, max(0, extra), -1):
                t = one(t, (1,)*r + (0,)*(k-1))
                c["input_steps"] += 1
            if extra < 0:
                for _ in range(r):
                    t = t[1]
                need(len(t) == 1, "no leftover binder")
                c["partial"] += 1
            else:
                out = expose(t, r)
                need(out == [0, call(0, tag)] + [I]*j + [K]*extra, "fields")
                need((len(out) == j+2) == (extra == 0), "arity")
                c["exact" if extra == 0 else "excess"] += 1
        for length in range(8):
            hits = []
            for j in range(8):
                answer = probe(0, tag, length)
                t = one(app((p["old"]["lift"](answer, 1),), lam(3, probe(2, tag, j))), ())
                need(t == answer, "constant")
                if len(expose(t, 0)) == 2+j:
                    hits.append(j)
            need(hits == [length], "spine length")
            c["constant_controls"] += 1


def algebra(c):
    a = range(3)
    pairs = list(product(a, repeat=2))
    parts = [(0, 1, 2), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 0, 0)]

    def respects(q, table):
        images = {}
        for x, y in pairs:
            k, v = (q[x], q[y]), q[table[3*x+y]]
            if images.setdefault(k, v) != v:
                return False
        return True

    for table in product(a, repeat=9):
        c["tables"] += 1
        rows = [table[3*x:3*x+3] for x in a]
        for rep in rows:
            if len(set(rep)) != 2 or any(rep[rep[x]] != rep[x] for x in a):
                continue
            if not respects(rep, table):
                c["failed_congruence"] += 1
                continue
            c["proper_selectors"] += 1
            for q in parts:
                if not respects(q, table):
                    continue
                # Independent join by intersection of every congruence above both.
                upper = [s for s in parts if respects(s, table)
                         and all(s[x] == s[y] for x, y in pairs
                                 if q[x] == q[y] or rep[x] == rep[y])]
                for x, y in pairs:
                    need(all(s[x] == s[y] for s in upper) ==
                         (q[rep[x]] == q[rep[y]]), "join")
                c["joins"] += 1
            for f in rows:
                b = list(a)
                for iteration in range(4):
                    b = [f[x] for x in b]
                    want = {rep[x] for x in a if rep[b[x]] == rep[x]}
                    z = list(a)
                    for _ in range(iteration+1):
                        z = [rep[f[x]] for x in z]
                    need({x for x in a if z[x] == x} == want, "fixed quotient")
                    c["returns"] += 1


def check():
    c = Counter()
    syntax(c)
    algebra(c)
    return dict(sorted(c.items()))


if __name__ == "__main__":
    result = check()
    need(result == json.loads((root / "results/quotient-representatives/trace.json").read_text()),
         "fixture")
    print(result)
