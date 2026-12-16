"""Raw C021 list stops, disagreement of slots, and lexical parent paths."""
from collections import Counter
from pathlib import Path
import json
import runpy

repo = Path(__file__).resolve().parents[2]
old = runpy.run_path(str(repo / "experiments/printed-answers/trace.py"))
lex = runpy.run_path(str(repo / "experiments/exit-diamond/trace.py"))
app, lam, one, need, redex, walk, I, K, omega, bind, encode = (
    old[k] for k in ("app", "lam", "one", "need", "redex", "walk", "I", "K",
                     "omega", "bind", "encode"))
lift = old["lib"]["old"]["lift"]
stats = Counter()


def fire(t, pos=()):
    stats["contractions"] += 1
    return one(t, pos)


def head(t, pos=()):
    u = t
    for i in pos:
        u = u[i]
    while not redex(u):
        need(isinstance(u, tuple) and len(u) == 2, "head stuck")
        pos, u = pos+(0,), u[0]
    return fire(t, pos)


def pack(v):
    return lam(1, app(0, lift(v, 1)))


# As in A047. Use a constant payload printer and keyed indices.
half = lam(2, app(0, app(1, 1, 0)))
theta = app(half, half)
index = lam(2, lam(2, 0))
partner = lam(1, index)
succ = lam(1, lam(2, lam(2, app(1, app(4, I, I, 1, 0)))))
printer = lam(1, pack(I))
sx = app(succ, "x")
front = bind(("f", "g", "x", "y", "z"),
             app("f", "x", app("c", app(printer, "x")),
                 app("f", sx, "y", app("g", sx), "z")))
tail = bind(("f", "g", "x"),
            app("f", sx, app("c", app(printer, app(partner, "x"))),
                app("g", sx), app("g", "x")))
gt = app(theta, bind(("u",), app(tail, app(theta,
         bind(("v",), app(front, "v", "u"))), "u")))
ft = app(theta, bind(("u",), app(front, "u", gt)))
f, g = (encode(t, ("c",)) for t in (ft, gt))


def address(t, depth=0, path=()):
    if isinstance(t, int):
        if t >= depth+1:
            need(t == depth+1, "unknown free name")
            yield path, depth
        return
    for i, u in enumerate(t):
        yield from address(u, depth+(len(t) == 1), path+(i,))


def check(t):
    ((p, d),) = list(address(t))
    need(p[-3:] == (1, 0, 1), "payload path")
    u = t
    for i in p[:-3]:
        u = u[i]
    need(u == app(d-1, pack(d)), "free wrapper and bound pack head")
    stats["wrappers"] += 1
    return p


def samples(t):
    check(t)
    for p, u in walk(t):
        if redex(u):
            check(fire(t, p))
            stats["internal and head trials"] += 1


def blocks():
    v = app(0, pack(1))
    k = index
    for level in range(3):
        nxt, initial = app(succ, k), app(g, k)
        x = y = app(f, k, v, initial)
        for _ in range(8):
            samples(x)
            x = head(x)
        for _ in range(6):
            samples(y)
            y = head(y, (1,))
        need(x == app(f, k, app(0, app(printer, k)),
                      app(f, nxt, v, app(g, nxt), initial)), "front")
        need(y == app(f, k, v, app(f, nxt, app(0, app(printer, app(partner, k))),
                                   app(g, nxt), initial)), "tail")
        # Expose just the two prints. The two old wrappers must disagree.
        x = fire(x, (0, 1, 1))
        y = fire(y, (1, 0, 0, 1, 1))
        need(check(x) != check(y), "opposite histories")
        # Bind the two free variables and supply I at the outer one.
        need(fire(app(lam(2, x), I)) == fire(app(lam(2, y), I)), "literal join")
        stats["different positions"] += 1
        k = nxt


def lookups():
    # Compare a free f with a restored binder whose body is a completed f.
    # The saved outside operand must have exactly the same lexical parent.
    machine = lex["machine"]
    for m in range(1, 10):
        l = lam(1, app(1, 0))
        t = 1
        for i in range(m):
            t = app(l if i % 2 else 0, t)
        for w in range(4):
            alt = lam(1, app(1, 0))
            for _ in range(w):
                alt = app(I, alt)
            x, y = app(0, t), app(alt, t)
            need(machine(x) == machine(y), "extra push retained")
            for _ in range(w+1):
                y = head(y)
            need(x == y, "actual beta at argument")
            stats["active comparisons"] += 1


if __name__ == "__main__":
    blocks()
    lookups()
    print(json.dumps(stats, sort_keys=True, indent=2))
