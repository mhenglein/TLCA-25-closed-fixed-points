"""Literal beta traces and finite controls for word arithmetic."""
from itertools import product
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
p = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
redex, one, walk, need = (p[k] for k in ("redex", "one", "walk", "need"))
I, K, omega = (p[k] for k in ("I", "K", "omega"))


# Resolve fresh names before running E004's two substitution algorithms.
def lam(names, body):
    for x in reversed(names.split()):
        body = ("lam", x, body)
    return body


def app(t, *args):
    for u in args:
        t = (t, u)
    return t


def raw(t, env=("state", "tag", "gate")):
    if isinstance(t, str):
        return env.index(t)
    if isinstance(t, int):
        return t
    if len(t) == 3:
        return (raw(t[2], (t[1],) + env),)
    return tuple(raw(a, env) for a in t)


def pair(x, y):
    return lam("sel", app("sel", x, y))


def guard(q, t):
    if isinstance(t, (int, str)):
        return t
    if len(t) == 1:
        return (guard(q, t[0]),)
    if len(t) == 3:
        return lam(t[1], guard(q, t[2]))
    return app(q, guard(q, t[0]), guard(q, t[1]))


def stage(q):
    data = [I, I, lam("unused", pair(K, I)), pair(I, I)]
    e, succ, partner, z = (app(q, guard(q, t)) for t in data)
    delta = lam("xx yy", app("yy", app(q, "xx", "xx", "yy")))
    theta = app(q, delta, delta)
    x, t = "index", app(succ, "index")
    u = lam("ff gg index slot tail", app(
        "ff", x, app("a", app(e, x)),
        app("ff", t, "slot", app("gg", t), "tail")))
    b = lam("ff gg index", app(
        "ff", t, app("a", app(e, app(partner, x))),
        app("gg", t), app("gg", x)))

    def j(w):
        return app(theta, lam("vv", app(q, u, "vv", w)))

    g = app(theta, lam("uu", app(q, b, j("uu"), "uu")))
    return j(g), g, e, z, app(succ, z), app(partner, z)


def layer(q, payload):
    f, g, _, z, _, _ = stage(q)
    return lam("a", app(f, z, app("a", payload), app(g, z)))


def row(d, q, c, y):
    for _ in range(d):
        y = layer(q, pair(c, y))
    return y


def controller(d):
    inner = row(d, "q", "param", "s")
    call = app("n", "n", "q", "param", inner)
    return lam("n q param s", row(1, "q", "param", call))


def traces():
    total = count = 0

    def step(t, path):
        nonlocal total
        total += 1
        return one(t, path)

    def head(t, n, prefix=()):
        for _ in range(n):
            pos = prefix
            a = t
            for k in prefix:
                a = a[k]
            while not redex(a):
                need(isinstance(a, tuple) and len(a) == 2, "head missing")
                a, pos = a[0], pos + (0,)
            t = step(t, pos)
        return t

    def normal(t):
        return not any(redex(a) for _, a in walk(t))

    f, g, e, z, nxt, b = stage(I)
    lo, hi = app(e, z), app(e, b)
    target = raw(lam("a", app(
        f, z, app("a", lo),
        app(f, nxt, app("a", hi), app(g, nxt), app(g, z)))))
    need(head(raw(layer(I, hi)), 10, (0,)) == target, "outer block")
    need(head(raw(layer(I, lo)), 8, (0, 1)) == target, "tail block")
    need(normal(raw(layer("gate", pair("tag", "state")))), "open gates")

    for d in (2, 3):
        n = controller(d)
        need(normal(raw(n)), "controller")
        for c, y in [("tag", "state"), (app(I, K), app(I, omega))]:
            start = raw(app(n, n, I, c, y))
            inner = row(d, I, c, y)
            target = raw(row(1, I, c, app(n, n, I, c, inner)))
            need(head(start, 4) == target, "open identity")
            count += 1
        # Full first round changes both independent inputs.
        t = raw(app(n, n, I, app(I, K), app(I, omega)))
        for pos in sorted((pos for pos, a in walk(t) if redex(a)),
                          key=len, reverse=True):
            t = step(t, pos)
        target = raw(row(1, I, K, app(n, n, I, K, row(d, I, K, omega))))
        need(head(t, 3) == target, "parallel inputs")

    # Nested pending binders under zero heads.
    for d in (1, 2, 3):
        def prefix(a, n):
            for _ in range(n):
                a = app(omega, a)
            return a

        v = raw(lam("u s", app(omega, app("u", "u", prefix("s", d)))))
        t = app(v, v, 0)
        for i in range(1, 6):
            t = step(t, (0, 0, 1) * (i - 1) + (0,))
        for i in range(5):
            t = step(t, (1,) * i)
        need(t == prefix(app(v, v, prefix(0, 5*d)), 5), "hidden heads")
    return dict(contractions=total, identities=count)


def action(w, d):
    # Direct action on integers, in reverse composition order.
    def at(t):
        for a in w:
            t = t + 1 if a == "A" else -d * t
        return t
    return at(0), at(1) - at(0)


def words():
    checks = equal = compatible = comparisons = 0
    cases = ["".join(w) for n in range(7) for w in product("AR", repeat=n)]
    for d in (2, 3, 4):
        def weight(w):
            return sum((-d) ** w[i+1:].count("R")
                       for i, a in enumerate(w) if a == "A")

        for w in cases:
            s = weight(w)
            m = w.count("R")
            need(action(w, d) == (s, (-d) ** m), "integer action")
            if m:
                i = max(0, (-s+d-1)//d)
                form = "R"*(m-1) + "A"*i + "R" + "A"*(s+d*i)
                need(action(w, d) == action(form, d), "normal form")
            for v in cases:
                checks += 1
                agree = weight(w+v) == weight(v+w)
                need(agree == (action(w+v, d) == action(v+w, d)), "commuting")
                if action(w, d) == action(v, d):
                    equal += 1
                if not agree or not w or not v or "R" not in w+v:
                    continue
                # Check common powers directly on integer arguments.
                k = min(m, v.count("R"))
                for l in range(1, k + 1):
                    if m % l or v.count("R") % l:
                        continue
                    t, r = divmod(s * (1 - (-d)**l), 1 - (-d)**m)
                    if r:
                        continue
                    i = max(0, (-t+d-1)//d)
                    root = "R"*(l-1) + "A"*i + "R" + "A"*(t+d*i)
                    need(all(action(root * (a.count("R")//l), d) == action(a, d)
                             for a in [w, v]), "root")
                    compatible += 1
                    break
                else:
                    raise AssertionError("no common root")

        # Compare independently chosen layer counts, not just the recurrence.
        for n in range(1, 5):
            counts = list(product(range(6), repeat=n))
            seen = {tuple(k[i] + (d*k[i-1] if i else 0) for i in range(n))
                    for k in counts}
            for offset in range(1, 7):
                meet = any((v[0] + offset,) + v[1:] in seen for v in seen)
                need(meet == (offset * d**(n-1) <= 5), "discrepancy")
                comparisons += 1

    return dict(word_pairs=checks, equal=equal, common_roots=compatible,
                depth_tests=comparisons)


if __name__ == "__main__":
    result = {**traces(), **words()}
    print(json.dumps(result, sort_keys=True))
    out = root / "results/reversed-orbits/trace.json"
    need(result == json.loads(out.read_text()), "stored result differs")
