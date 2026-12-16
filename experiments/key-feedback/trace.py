"""Key-feedback controls. No implementation of the universal enumeration."""
from collections import Counter
from itertools import count, product
from pathlib import Path
import json
import runpy

lab = runpy.run_path(str(Path(__file__).resolve().parents[1] / "labelled-cut/trace.py"))
at, plain, depth, label, step, probe = (
    lab[k] for k in ("at", "plain", "depth", "label", "step", "probe"))
walk, app, lam, need, redex, I, K, omega = (
    probe[k] for k in ("walk", "app", "lam", "need", "redex", "I", "K", "omega"))
sigma = lam(3, app(2, 0, app(1, 0)))
u = lam(1, app(0, I, I, I))
q = lam(1, app(0, I, 0))
stats = Counter()


def code(t, p):
    if isinstance(t, str):
        return app(p, sigma if t == "s" else K)
    return app(code(t[0], p), code(t[1], p))


def make(g, m, skip):
    # In D(p) the binders available in the body are s,x,r,p.
    second = lam(1, app(code(m, 4), 0, app(0, 2)))
    d = lam(2, app(0, app(code(g, 3), 1), app(3, second)))
    call = app(0, u, I)
    r = app(call if skip else app(1, call), q, 0)
    e = lam(2, app(1, d, r))
    need(not any(redex(t) for _, t in walk(e)), "E normal")
    return app(q, e)


def wh(t):
    x, p = plain(t), ()
    while not redex(x):
        need(isinstance(x, tuple) and len(x) == 2, "no head step")
        p, x = p+(0,), x[0]
    stats["steps"] += 1
    return step(t, p)


def child(t, p):
    for _ in range(2000):
        if plain(t) == p:
            return t
        t = wh(t)
    raise AssertionError("gate fuel")


def gate(g, m, skip=False):
    p = make(g, m, skip)
    t = label(p, count())
    after = wh(wh(wh(t)))
    r = at(after, (1,))
    need(plain(at(after, (0, 0))) == I, "repair stop")
    a = child(r, p)
    seen = set(depth(at(a, (0,))[0])) | {at(t, (0,))[0][0]}
    missed = {pos for pos, _ in walk(p) if at(t, pos)[0][0] not in seen}
    if skip:
        need({(0, 0, 0, 1), (0, 0, 0, 1, 0)} <= missed, "lost identity")
        stats["negative_controls"] += 1
        return
    need(missed == {(), (0, 0)}, "two readings")
    stats["sites"] += len(seen)
    exposed = wh(wh(after))
    left = at(exposed, (0, 0, 1, 1))
    right = at(wh(at(exposed, (0, 1))), (0, 1, 1))
    for term in (left, right):
        need(plain(term) == plain(r), "recursive argument")
        opened = child(term, p)
        need(at(opened, (0,))[0] == at(a, (0,))[0], "new Q word")
        stats["copied"] += 1
    stats["gates"] += 1

def forest_controls():
    # Two literal normal generators with a threaded key c. Use open
    # variable a. Skip the increasing index in this one-print control.
    # Binders f,g,c,y,z.
    f = lam(5, app(4, 4, 3, 2, app(5, lam(1, app(0, 3, I))),
                   app(app(4, 4, 3, 2, 1, app(3, 4, 3, 2)), 0)))
    # Binders f,g,c.
    g = lam(3, app(app(2, 2, 1, 0, app(3, lam(1, app(0, 1, I))),
                        app(1, 2, 1, 0)), app(1, 2, 1, 0)))
    need(not any(redex(t) for a in (f, g) for _, t in walk(a)), "normal halves")
    b = app(I, omega)
    w = lam(1, app(0, b, I))
    end = app(g, f, g, b)
    start = app(f, f, g, b, app(0, w), end)
    t = label(start, count())
    front, inner = (0, 1), (1, 0, 0, 1)
    old = at(t, front+(0,))[0][0]
    keys = [at(t, p)[0][0] for p in ((0, 0, 1), (1, 1))]
    # Front block and tail block give the exact same bare endpoint.
    x, y = t, t
    for _ in range(5):
        x = wh(x)
    for i in (2, 1, 0):
        y = step(y, (1,)+(0,)*i)
        stats["steps"] += 1
    need(plain(x) == plain(y) == app(f, f, g, b, app(0, w), app(start, end)),
         "two readings")
    for tree, chosen, other in ((x, inner, front), (y, front, inner)):
        need(old in depth(at(tree, chosen+(0,))[0]), "old wrapper")
        need(old not in depth(at(tree, other+(0,))[0]), "new wrapper")
        k = other+(1, 0, 0, 1)
        need(plain(at(tree, k)) == b, "literal key")
        need(keys[0 if tree == x else 1] in depth(at(tree, k)[0]), "source")
        tree = step(tree, k)
        stats["steps"] += 1
        need(plain(at(tree, k)) == omega, "key advance")


def waves(limit):
    # Abstract simultaneous births in the A123 forest. Each old stage
    # makes one child and every old terminal does too.
    layers = [(0, None)]
    for n in range(1, limit+1):
        nxt = []
        for level, birth in layers:
            nxt.append((level, (level, n)))
            nxt.append((level+1, birth))
            nxt.append((level+1, (level, n)))
        layers = nxt
        for level, birth in layers:
            if birth is not None:
                j, r = birth
                need(j < r <= n and j+1+n-r <= n, "trial index budget")
                stats["birth_checks"] += 1
        need(len(layers) == 3**n and max(i for i, _ in layers) == n, "wave")
    stats["last_slots"] = len(layers)


if __name__ == "__main__":
    trees = ["s", "k", ("s", "k"), ("k", ("s", "k"))]
    for g, m in product(trees, repeat=2):
        gate(g, m)
        gate(g, m, True)
    stats["gate_steps"] = stats["steps"]
    forest_controls()
    waves(9)
    print(json.dumps(stats, sort_keys=True))
