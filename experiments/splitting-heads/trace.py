"""Literal cell returns and the finite root test. Python 3.12, no packages."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import runpy

p = runpy.run_path(str(Path(__file__).resolve().parents[1]
                      / "regular-separation/probe.py"))
app, lam, I, omega, one, need, redex = (
    p[k] for k in ("app", "lam", "I", "omega", "one", "need", "redex"))
lift = p["old"]["lift"]
snd = lam(2, 0)
counts = Counter()


def step(t, path=()):
    counts["beta_steps"] += 1
    return one(t, path)


def spine(t):
    path = ()
    while isinstance(t, tuple) and len(t) == 2:
        if redex(t):
            return path
        path, t = path+(0,), t[0]
    return None


def wh(t):
    for _ in range(200):
        pos = spine(t)
        if pos is None:
            return t
        t = step(t, pos)
    raise RuntimeError("head check inconclusive")


def binder(t):
    return isinstance(t, tuple) and len(t) == 1


def binary(t):
    return isinstance(t, tuple) and len(t) == 2


def open_cell(t):
    t = wh(t)
    if binder(t):
        x = wh(t[0])
        if binary(x) and binary(x[0]) and x[0][0] == 0:
            return x[1]
    return None


def tail_arg(body, k):
    for _ in range(k):
        body = open_cell(body)
        if body is None:
            return None
    result = wh(body)
    if binary(result) and result[0] == k:
        return result[1]
    return None


def good_root(t, k):
    for _ in range(100):
        pos = spine(t)
        if pos is None:
            return False
        if not pos:
            n = tail_arg(t[0][0], k)
            if n is not None:
                b = wh(t[1])
                need(binder(b), "second half expected")
                j = tail_arg(b[0], k)
                if j is not None:
                    counts["tests_of_N"] += 1
                    if wh(n) == k:
                        counts["tests_of_J"] += 1
                        if wh(j) == k:
                            return True
        t = step(t, pos)
    raise RuntimeError("walk inconclusive")


def early(t, k, limit):
    for i in range(limit+1):
        if good_root(t, k):
            return i
        t = open_cell(t)
        need(t is not None, "lost cell")
    return None


def cell(a, t):
    return (app(0, lift(a, 1), lift(t, 1)),)


def cells(xs, t):
    for a in reversed(xs):
        t = cell(a, t)
    return t


def mark(r, k, value, t):
    return app(r, I, *([snd]*k), (lift(value, 1),), t)


def word(width, length, q, tail):
    data = []
    for _ in range(length):
        prefix = [app(q, cells(data, tail))] + [omega]*(width-1)
        data = prefix+data
    return data


def check_gate(width, length, q, tag):
    k = width*length
    raw = word(width, length, q, app(0, 0))
    raw[0] = mark(0, k, raw[0], tag)
    a = (cells(raw, app(0, 0)),)
    x = app(a, a)
    want = cells(word(width, length, q, x), x)
    full = step(x)
    # Expose the installed digit without running the old digit.
    path = (0, 0, 1)
    for _ in range(6*k+10):
        if full == want:
            break
        u = full
        for i in path:
            u = u[i]
        pos = spine(u)
        need(pos is not None, "marker got stuck")
        full = step(full, path+pos)
    need(full == want, "installed digit")
    counts["exact_returns"] += 1
    for offset in (0, 1, k+1):
        term = app(I, cells([omega]*offset, x))
        for j in sorted({1, k, k+1}):
            need(early(term, j, offset) == (offset if j == k else None),
                 "root or width decision")
            counts["depth_checks"] += 1


def control(k):
    b = lam(2, cells([omega]*k, app(1, 1, 0)))
    x = app(b, b, app(omega, I))
    need(step(step(x, (0,))) == cells([omega]*k, x), "register return")
    need(early(x, k, 2*k) is None, "register confused with half")
    counts["bounded_register_controls"] += 1
    # Internal work in both the body and the second occurrence.
    c = (app(I, cells([omega]*k, app(app(I, 0), app(I, 0)))),)
    need(good_root(app(I, app(c, app(I, c))), k), "delayed halves")
    counts["delayed_halves"] += 1
    # N fails first or J fails second. The installed tail continues
    # with an actual productive stream in both cases.
    a = (cells([omega]*k, app(0, 0)),)
    d = (cells([omega]*k, app(0, a)),)
    need(not good_root(app(d, a), k), "wrong N")
    need(not good_root(app(a, d), k), "wrong J")
    need(early(app(a, d), k, 4*k) is not None, "missed later call")
    counts["wrong_operands"] += 2


def main():
    for k in range(1, 8):
        control(k)
    for w, n, q, b in product((1, 2, 3), (1, 2), (I, omega), (I, omega)):
        check_gate(w, n, q, b)
    for length, k in product(range(2, 10), range(1, 20)):
        for n in range(1, 13):
            if (n*length) % k:
                continue
            if k % length:
                for i in range(0, n*length, length):
                    need((i+k) % (n*length) % length != 0, "digit shift")
                    counts["forced_digits"] += 1
    print(json.dumps(dict(counts), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
