"""Small beta controls for #149. No search for solutions or for a power guard."""
from pathlib import Path
from runpy import run_path

# Reuse E001's de Bruijn contractor and independent named replay.
core = run_path(str(Path(__file__).resolve().parents[1] / "fixed-descent/control.py"))
app, lam, run, steps, check = (core[k] for k in ("app", "lam", "run", "steps", "check"))
I, K, Z = core["I"], core["K"], core["omega"]
A, B, C = Z, app(Z, I), app(Z, K)
L = lam(2, 0)
calls = 0


def fire(t, path):
    global calls
    out = run(t, path)
    calls += 1
    return out


def reaches(t, goal):
    """Check one specified head path. A bound never proves inequivalence."""
    for _ in range(64):
        if t == goal:
            return
        op, path = t, ()
        while isinstance(op, tuple) and len(op) == 2:
            if isinstance(op[0], tuple) and len(op[0]) == 1:
                break
            op, path = op[0], path + (0,)
        else:
            break
        t = fire(t, path)
    raise RuntimeError("UNKNOWN: specified head path not verified")


def rigid(t):
    # All one-step reducts are the same literal tree, including binder steps.
    for path, u in steps(t):
        check(fire(t, path) == u == t)


def power(m, t):
    for _ in range(m):
        t = app(Z, t)
    return t


def label(x):
    # Only a control. D = lambda d x. Omega (d d x).
    d = lam(2, app(Z, app(1, 1, 0)))
    return app(d, d, x)


def probe():
    # The right column gives representatives proved by paths and rigidity.
    sample = [(A, A), (B, B), (C, C), (I, I), (K, K),
              (app(I, A), A), (app(K, B, Z), B), (app(I, C), C)]
    values = {v for _, v in sample}
    check(len(values) == 5)
    for v in values:
        rigid(v)
    for x, v in sample:
        reaches(x, v)
    probes, covered, left, right = set(), set(), set(), set()
    joins = 0
    for m, (_, code) in enumerate(sample):
        h = lam(1, power(m, 0))
        token = power(m, I)
        reaches(app(h, I), token)
        rigid(token)
        check(token not in probes)
        probes.add(token)
        for x, _ in sample:
            common = power(m, label(x))
            reaches(app(h, label(x)), common)
            t = label(x)
            for depth in range(m):
                path = (1,) * depth
                t = fire(fire(t, path + (0,)), path)
            check(t == common)
            joins += 1
        # R_m consists of the two base pairs plus the one indexed answer.
        relation = {(A, A), (B, B), (code, C)}
        row = {x: {y for u, y in relation if u == x} for x in values}
        check(not row[A] & row[B])
        check(len({x for x in values if row[x]}) <= 3)
        left.update(row[A])
        right.update(row[B])
        covered.update(x for x in values if C in row[x])
        for _, y in relation:
            reaches(app(I, y), y)
    check(covered == values and left & right == {C})
    check(len(left | right) == 3)
    print(f"{joins} image joins, {len(probes)} rigid probes, "
          f"{len(covered)} classes covered, 3 outputs, 1 shared across rows")


def split_and_constant():
    # E x = lambda k. k x, D z = z I. Test the lift E F D on a split copy.
    enc = lam(2, app(0, 1))
    dec = lam(1, app(0, I))
    for x in (A, B, C, I, K):
        ex = lam(1, app(0, x))
        reaches(app(enc, x), ex)
        reaches(app(dec, ex), x)
        # The projection to the split copy fixes E x, including under lambda.
        lift = lam(1, app(enc, app(I, app(dec, 0))))
        result = fire(fire(app(lift, ex), ()), ())
        for _ in range(4):
            result = fire(result, (0, 1))
        check(result == ex)
        # A one-answer operator commutes with the test recoding.
        const = lam(1, A)
        reaches(app(lam(1, label(A)), label(x)), label(A))
        check(fire(label(app(const, x)), (1,)) == label(A))
    print("5 split and singleton controls")


def select(i):
    body = 0
    for _ in range(i):
        body = app(body, L)
    return lam(1, app(body, K))


def table(entries):
    tail = I
    for item in reversed(entries):
        tail = lam(1, app(0, item, tail))
    return lam(1, app(0, tail))


def substitute_columns():
    # The finite return used on a hypothetical collision. No simulation of
    # a divergent computation or assertion that the guard is in this table.
    trials = 0
    for i in range(3):
        for j in range(3):
            if i == j:
                continue
            for m in range(3):
                for n in range(3):
                    entries = [I] * 3
                    entries[i], entries[j] = lam(m, A), lam(n, B)
                    w = table(entries)
                    reaches(app(w, select(i), *([C] * m)), A)
                    reaches(app(w, select(j), *([Z] * n)), B)
                    trials += 1
    print(f"{trials} two-column assignments")


if __name__ == "__main__":
    probe()
    split_and_constant()
    substitute_columns()
    print(f"PASS: {calls} contractions checked both ways")
