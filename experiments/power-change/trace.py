"""Pure beta checks for the pointwise power obstruction. Python 3.12."""
from collections import Counter
from pathlib import Path
import json
import runpy

p = runpy.run_path(str(Path(__file__).resolve().parents[2]
                      / "experiments/regular-separation/probe.py"))
one, walk, need, app, lam, redex, I, K, omega, sub = (
    p[k] for k in ("one", "walk", "need", "app", "lam", "redex",
                   "I", "K", "omega", "subst"))
lift = p["old"]["lift"]
stats = Counter()


def fire(t, path):
    stats["dual_checked_steps"] += 1
    return one(t, path)


def normalize(t):
    for _ in range(300):
        path = next((a for a, u in walk(t) if redex(u)), None)
        if path is None:
            return t
        t = fire(t, path)
    raise AssertionError("normalization bound")


def developments(t, path=()):
    if isinstance(t, tuple):
        for i, a in enumerate(t):
            yield from developments(a, path+(i,))
        if redex(t):
            yield path


def full(t):
    for path in developments(t):
        t = fire(t, path)
    return t


def holes(t, depth=0, path=()):
    if isinstance(t, int):
        if t == depth:
            yield path
    else:
        for i, u in enumerate(t):
            yield from holes(u, depth+(len(t) == 1), path+(i,))


def tag(c, t):
    return app(c, (app(0, lift(c, 1), t),))


def has(t, part, depth=0):
    return t == lift(part, depth) or (
        isinstance(t, tuple) and any(has(x, part, depth+(len(t) == 1)) for x in t))


def level(c, y, b):
    return app(b, app(c, b, y))


def iteration(c, y, b, k):
    for _ in range(k):
        y = level(c, y, b)
    return y


def powers():
    # c and y free, b either a third free variable or a closed combinator.
    for k in range(2, 7):
        body = iteration(2, 0, 1, k)
        h = lam(2, body[1])  # strip the outer b
        for b in (2, I, K, lam(2, 0)):
            l = normalize(level(h, 1, b))
            r = normalize(iteration(0, 1, b, k))
            need(l == r, "wrong power")
            stats["power_joins"] += 1


def transient(c, y, t):
    return lam(2, app(lift(y, 2), (I,), app(1, tag(lift(c, 2), t))))


def driver(row):
    return lam(3, row(1, app(2, 2, 1, 0)))


def readout(row, steps, t):
    # In an open reading R, hole index 0, parameter index 1. In the
    # realized term, only index 0 (parameter) remains free.
    r, u, a = 0, driver(row), tag(0, t)
    body = row(1, 0)
    v = app(u, u, 0, a)
    for _ in range(steps):
        v = full(v)
        r, u, body = full(r), full(u), full(body)
        for path in holes(r):
            v = fire(v, path+(0,))
            v = fire(v, path)
            stats["finished_calls"] += 1
        r = sub(lift(r, 1, 1), body)
        need(v == sub(r, app(u, u, 0, a)), "reading does not commute")
    return r, u, v


def check():
    powers()
    rows = {
        "identity": lambda c, y: y,
        "develop_twice": lambda c, y: app(I, I, y),
        "last_argument": lambda c, y: app(y, I),
        "divergent": lambda c, y: app(omega, y),
        "duplicate": lambda c, y: app(c, y, y, c),
        "counterfeit": lambda c, y: transient(c, y, I),
        "erase_later": lambda c, y: (app(0, app(lift(y, 1), (I,))),),
    }
    for name, row in rows.items():
        r, u, v = readout(row, 4, K)
        if name == "counterfeit":
            need(has(v, tag(0, I)), "missing counterfeit")
            n, w = r, v
            for _ in range(32):
                path = next((p for p, b in walk(n) if redex(b)), None)
                if path is None:
                    break
                n, w = fire(n, path), fire(w, path)
            need(n == lam(2, app(2, (I,), I)), "wrong power normal form")
            need(w == sub(n, app(u, u, 0, tag(0, K))), "lifted cleanup")
            need(not has(w, tag(0, I)) and has(w, tag(0, K)), "failed cleanup")
        if name == "erase_later":
            need(not list(holes(normalize(r))), "failed erasure")
            continue
        for t in (I, K, omega):
            u, a = driver(row), tag(0, t)
            start = app(u, u, 0, a)
            now = seen = {start}
            for _ in range(6):
                after = set()
                for term in now:
                    need(has(term, a), "lost real tag")
                    for path, subterm in walk(term):
                        if redex(subterm):
                            after.add(fire(term, path))
                now = after - seen
                seen = seen | now
            need(all(has(t1, a) for t1 in now), "lost tag at bound")
            stats["distinct_endpoints_by_case"] += len(seen)
    # Hidden disagreement at one open application if the operator is a zero.
    expanded = (app(omega, 0),)
    need(fire(app(expanded, 0), ()) == app(omega, 0), "eta control")
    need(full(omega) == omega and full(expanded) == expanded, "zero control")
    print(json.dumps(dict(stats), indent=2, sort_keys=True))


if __name__ == "__main__":
    check()
