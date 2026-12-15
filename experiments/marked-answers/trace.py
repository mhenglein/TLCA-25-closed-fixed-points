"""Finite path checks for the two hidden streams. Python 3.12, deterministic."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
ops = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, one, need = (ops[k] for k in ("app", "lam", "one", "need"))
lift = ops["old"]["lift"]
I, left, omega = (ops[k] for k in ("I", "K", "omega"))
right = lam(2, 0)


def pair(x, y):
    return (app(0, lift(x, 1), lift(y, 1)),)


def d(z, x):
    return lam(2, app(lift(z, 2), app(1, 1, pair(lift(x, 2), 0))))


def r(z, x, s):
    body = d(z, x)
    return app(body, body, s)


def stream(g, x):
    t = lam(2, pair(0, app(1, 1, app(lift(g, 2), 0))))
    return app(t, t, x)


def power(f, n, x):
    for _ in range(n):
        x = app(f, x)
    return x


def components():
    # Model of §3 after cancellation. Three distinct classes I, Ω, Ω I.
    # K is represented by None. Compare signed offsets -3,...,3 at depth 4.
    cases = []
    words = set()
    entries = range(3)
    for t in entries:
        keep = [x for x in entries if x == 0 or x == t or (t == 0 and x == 1)]
        need(len(keep) == 2 and t in keep, "fixed count at parameter")
        for x in entries:
            u = (x, None)
            v = (x, None if x in keep else (t, x))
            for offset in range(-3, 4):
                # The final digit repeats forever. Every prefix ends before it.
                word = (u,) * (4 - offset) + (v,) * (4 + offset)
                words.add(word)
                cases.append((x, t, offset, x in keep, word))
    for x, t, i, a, w in cases:
        for y, s, j, b, z in cases:
            eq = x == y and ((a and b) or (t == s and i == j))
            need((w == z) == eq, "signed comparison")
    return [len(cases), len(words), len(cases)**2]


def check():
    steps = 0

    def run(t, *paths):
        nonlocal steps
        for p in paths:
            t = one(t, p)
            steps += 1
        return t

    def read(t, which):
        return run(app(t, which), (), (0,), ())

    # Both streams. Use a fixed x of G = K x with arbitrary reductions in x.
    positive = 0
    for z in [omega, app(omega, I)]:
        for x in [I, omega, app(omega, I), app(I, omega)]:
            g = (x,)
            s = stream(g, x)
            target = pair(x, s)
            need(run(s, (0,), (), (0, 1, 1)) == target, "M stream")
            c = stream(I, x)
            n = r(z, x, stream(I, app(g, x)))
            need(run(n, (1, 1)) == r(z, x, c), "N to J")
            for t in [s, c]:
                a = r(z, x, t)
                z_a = app(z, a)
                join = app(z, r(z, x, pair(x, t)))
                need(run(a, (0,), ()) == join, "outer")
                hole = (1, 1)
                need(run(z_a, hole + (0,), hole, hole + (0, 1, 1)) == join,
                     "fixedness join")
                positive += 1

    # Off the diagonal, read the actual offending digits. Never normalize x.
    negative = 0
    for x, y in [(I, omega), (omega, I), (omega, app(omega, I))]:
        g = (y,)
        m = run(stream(g, x), (0,), ())
        need(read(m, left) == x, "first M digit")
        tail = run(read(m, right), (0,), ())
        need(run(read(tail, left), ()) == y, "second M digit")
        c = run(stream(I, app(g, x)), (0,), ())
        need(run(read(c, left), ()) == y, "first N digit")
        negative += 2

    # Open rigid f,b. Unfold the recursive call under a pending binder
    # before contracting the binder. Check the selected digit after copying.
    f, b = 1, 0
    open_cases = 0
    for e in range(3):
        for h in range(3):
            u, v = power(f, e, b), power(f, h, b)
            s = stream(f, u)
            start = app(d(f, u), d(f, v), s)
            inner = (0, 0, 1)
            got = run(start, (0,), inner + (0,), inner, ())
            want = power(f, 2, r(f, v, pair(v, pair(u, s))))
            need(got == want, "pending D")
            got = run(s, (0,), (0, 0, 0, 1, 0), (0, 0, 0, 1), ())
            want = pair(u, pair(app(f, u), stream(f, power(f, 2, u))))
            need(got == want, "pending T")
            open_cases += 1

    # In each case the last two digits have consecutive exponents.
    conflicts = 0
    for c in range(4):
        s = stream(f, power(f, c, b))
        for i in range(8):
            head = run(s, (0,), ())
            need(read(head, left) == power(f, c + i, b), "stream digit")
            s = read(head, right)
            need(s == stream(f, power(f, c + i + 1, b)), "stream tail")
            for k in range(2, 7):
                need((c + i) % k != (c + i + 1) % k, "consecutive classes")
                conflicts += 1
    return dict(joins=positive, unequal_digits=negative, pending=open_cases,
                residue_checks=conflicts, contractions=steps, component_model=components())


if __name__ == "__main__":
    actual = check()
    print(json.dumps(actual, sort_keys=True))
    expected = root / "results/marked-answers/trace.json"
    need(json.loads(expected.read_text()) == actual, "stored results differ")
