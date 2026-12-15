"""Replay the power proof's two cofinal stages, and test a varying digit.
Finite deterministic checks only. Python 3.12.
"""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
o = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, P, omega = (o[k] for k in ("app", "lam", "I", "K", "J", "omega"))
one, walk, redex, need = (o[k] for k in ("one", "walk", "redex", "need"))
lift = o["old"]["lift"]


def pair(x, y):
    return (app(0, lift(x, 1), lift(y, 1)),)


def stage(e, i):
    return lam(2, app(1, P, 0, lift(e, 2), lift(i, 2)))


def succ(i):
    return lam(2, app(0, lift(i, 2)))


def check_driver(run):
    # The certificate check is replaced by a known branch. e is inert data.
    e = succ(K)
    i = K
    for yes in [False, True]:
        branch = (I,) if yes else app(2, 2, stage(1, succ(0)))
        step = lam(3, branch)
        w = lam(2, app(0, o["code"](step), 1))
        for _ in range(1 if yes else 6):
            t = app(w, w, stage(e, i))
            need([p for p, v in walk(t) if redex(v)] == [(0,)], "unique redex")
            t = run(t, (0,), (), (0,), ())
            need(t == app(o["code"](step), P, w, e, i), "program arguments")
            pre = (0, 0, 0)
            t = run(t, pre)
            for p in o["restore"](t[0][0][0], step):
                t = run(t, pre + p)
            need(t == app(step, w, e, i), "restored step")
            t = run(t, (0, 0), (0,), ())
            if yes:
                need(t == (I,), "successful branch")
            else:
                i = succ(i)
                need(t == app(w, w, stage(e, i)), "next literal stage")
    return 7


def d(a, x):
    return lam(2, app(lift(a, 2), app(1, 1, pair(lift(x, 2), 0))))


T = lam(2, pair(0, app(1, 1, 0)))


def stream(digits, x):
    t = app(T, T, x)
    for a in reversed(digits):
        t = pair(a, t)
    return t


def layers(n, body):
    for _ in range(n):
        body = app(omega, body)
    return body


def width(t):
    if isinstance(t, int):
        return 0
    return max(int(redex(t)), sum(width(c) for c in t))


def check_stream(run):
    # Two independent free digits u,v and a third free variable w.
    # Their values differ to detect any exchange of positions.
    counts = []
    for n in range(4):
        for size in range(3):
            ds = list(range(3, 3 + size))
            a, b = d(omega, 0), d(omega, 1)
            start = layers(n, app(a, b, stream(ds, 2)))
            paths = sorted((p for p, v in walk(start) if redex(v)),
                           key=len, reverse=True)
            t = start
            counts.append(width(t))
            for p in paths:  # develop inside first
                t = run(t, p)
                need(width(t) > 1, "width at intermediate stage")
            pre = (1,) * n
            tail = pre + (1,) + (0, 1) * size
            t = run(t, tail, pre)
            want = layers(n + 1, app(b, b, stream([0] + ds + [2], 2)))
            need(t == want, "full development and two binder consumptions")
            t = run(t, pre + (1, 0), pre + (1,))
            want = layers(n + 2, app(b, b, stream([1, 0] + ds + [2], 2)))
            need(t == want, "second digit did not recur")
            s = t
            for _ in range(n + 2):
                s = s[1]
            value = run(app(s[1], K), (), (0,), ())
            need(value == 1, "read back the second digit")
    return counts


def check_collapse(run):
    n = 0
    for x in [I, K, omega, app(I, omega), 0]:
        body = d((I,), x)
        got = run(app(body, body, stream([], x)), (0,), (), ())
        need(got == I, "a successful trigger must collapse all digits")
        n += 1
    return n


def check():
    total = 0

    def run(t, *ps):
        nonlocal total
        for p in ps:
            t = one(t, p)
            total += 1
        return t

    return dict(stages=check_driver(run), widths=check_stream(run),
                collapse=check_collapse(run), contractions=total)


if __name__ == "__main__":
    result = check()
    print(json.dumps(result, sort_keys=True))
    out = root / "results/forcing-power/trace.json"
    need(result == json.loads(out.read_text()), "stored result differs")
