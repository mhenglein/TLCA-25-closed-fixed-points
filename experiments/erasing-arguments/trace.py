"""Finite beta checks for the argument-erasure note. No random input."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
pr = runpy.run_path(str(root/"experiments/regular-separation/probe.py"))
app, lam, walk, redex, one, need, code = (pr[n] for n in
    ("app", "lam", "walk", "redex", "one", "need", "code"))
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

    def normal(self, t):
        # Only terms with prescribed finite paths. Do not fire literal Omega.
        for _ in range(500):
            p = next((p for p, a in walk(t) if redex(a) and a != O), None)
            if p is None:
                return t
            t = self.step(t, p)
        raise AssertionError("incomplete trace")


def numeral(n):
    t = 0
    for _ in range(n):
        t = app(1, t)
    return lam(2, t)


def stages(run):
    d = lam(3, app(1, I, 1, 0, 2))
    succ = lam(3, app(1, app(2, 1, 0)))
    miss = app(0, 0, 2, app(succ, 1))
    hit = lam(2, I)
    # Pure miss program and a bounded predicate true for positive n.
    zero = lam(1, app(0, lam(1, lam(2, 0)), K))
    programs = [lam(3, miss), lam(3, app(zero, 1, miss, hit))]
    records = []
    for i, check in enumerate(programs):
        c = code(check)
        for n in range(6):
            w = app(d, d, c, numeral(n))
            need([p for p, a in walk(w) if redex(a)] == [(0, 0)], "stage shape")
            for k, prefix in enumerate((app(d, d), app(d, d, c)), 1):
                need(len(run.head(prefix, k)) == 1, "proper prefix")
            need(run.head(w, 3) == app(c, I, c, numeral(n), d), "stage start")
            # Normalize with the next d and c still free.
            ans = run.normal(app(c, I, 0, numeral(n), 1))
            success = i == 1 and n > 0
            expected = hit if success else app(1, 1, 0, numeral(n+1))
            need(ans == expected, "program")
            records.append(int(success))
    return records


def labels(run):
    l = lam(6, app(4, I))
    trials = 0
    for f in (I, K, O):
        q = code(f)

        def half(t):
            return lam(1, app(0, l, q, lift(t, 1), app(0, 0)))

        bare = app(half(I), half(I))
        tags = [O, app(O, 0), bare, app(K, bare), 0, app(1, 0)]
        for s, t in product(tags, repeat=2):
            u = app(half(t), half(t))
            need(run.head(app(half(s), half(t)), 8) == app(q, I, u),
                 "mixed labels")
            trials += 1
    return trials


def encode(t, names, free):
    """Small named input language. Strings are variables, pairs application."""
    if isinstance(t, str):
        return names.index(t) if t in names else len(names)+free.index(t)
    if len(t) == 3:
        return lam(1, encode(t[2], (t[1],)+names, free))
    return tuple(encode(a, names, free) for a in t)


def bind(xs, body):
    for x in reversed(xs):
        body = ("lambda", x, body)
    return body


def rows(run):
    # One row keeps w and drops x. Another drops both u and v.
    # Check nested calls in a kept field, an omitted field, and under a.
    def state(*args):
        return bind("k", app("p", app("k", *args)))

    def change(*updates):
        return bind("k", app("b", bind("x", app("k", *updates))))

    y = bind("wx", app("Z", "w", state("x")))
    r = bind("uv", app("R", state("u", "v")))
    checks = 0
    for left, right in product(["x", app("a", "x"), app(r, "w", "x"),
                                bind("d", app(y, "d", "x"))], repeat=2):
        body = app(y, app(r, left, right), app(y, "w", left), app(r, right, left))
        transformed = app("Z", app("R", change(left, right)),
                          change(app(y, "w", left)), app("R", change(right, left)))
        normal = bind("wxa", body)
        lifted = bind("wx", app(bind("wba", transformed), "w", state("x")))
        direct, via = (run.normal(encode(t, (), "pZR")) for t in (normal, lifted))
        need(direct == via, "continuation")
        checks += 1
    return checks


def negative(run):
    # Section 6 with the omitted name x. Index 0 outside the binders is free.
    x = lam(2, app(O, app(0, K)))
    f = lam(3, app(2, 1, lam(1, app(0, app(1, K), 2))))
    t = lam(2, app(2, 0))
    generic = lam(2, app(2, lam(1, app(0, app(1, K), 2))))
    need(run.normal(app(f, x)) == x, "actual fixed point")
    need(run.normal(app(f, app(f, 0))) == run.normal(app(f, 0)), "idempotence")
    need(run.normal(app(f, t)) == generic, "generic result")
    need(not any(redex(a) for _, a in walk(generic)), "normal")
    need(run.normal(app(lam(1, I), app(0, 1))) == I, "first axis")
    need(run.normal(app(0, app(lam(1, I), 1))) == app(0, I), "second axis")


def check():
    run = Trace()
    records, mixed, controls = stages(run), labels(run), rows(run)
    negative(run)
    return {"program_hits": records, "mixed_calls": mixed, "row_tests": controls,
            "negative_controls": 5, "contractions": run.steps}


if __name__ == "__main__":
    answer = check()
    print(json.dumps(answer, sort_keys=True))
    need(answer == json.loads((root/"results/erasing-arguments/trace.json").read_text()),
         "changed result")
