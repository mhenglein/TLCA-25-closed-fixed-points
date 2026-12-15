"""Switching graph and weak-head controls. No simulation of the classifier kernel."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
p = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, omega, one, need, redex = (
    p[k] for k in ("app", "lam", "I", "K", "omega", "one", "need", "redex"))
lift = p["old"]["lift"]


def graph(c):
    for n in range(1, 5):
        for s in product(range(n), repeat=n):
            for modes in product(range(2), repeat=n):
                # Read all cyclic words at the vertices.
                predicted = False
                for i in range(n):
                    path = []
                    while i not in path:
                        path.append(i)
                        i = s[i]
                    predicted |= all(modes[j] != modes[s[j]] for j in path[path.index(i):])
                c["graphs"] += 1
                c["live"] += predicted
                # Propagate the constant answer on the full time expansion.
                for d in range(1, 6):
                    killed = {(j, i) for j in range(d) for i in range(n)
                              if modes[i] == modes[s[i]]}
                    q = -1
                    while q != len(killed):
                        q = len(killed)
                        killed.update((j, i) for j in range(d) for i in range(n)
                                      if ((j-1) % d, s[i]) in killed)
                    need((len(killed) < n*d) == predicted, "power test")
                    c["powers"] += 1


def pair(a, b):
    return lam(1, app(0, lift(a, 1), lift(b, 1)))


def expose(a, b):
    # Surrogate abstraction retaining both fields in the original pair.
    return lam(1, app(0, lift(pair(a, b), 1)))


def pending(c):
    shift = lam(1, pair(I, 0))
    modes = [I, omega, K, app(omega, I)]
    for n in range(1, 5):
        index = [lam(n, n-i-1) for i in range(n)]
        for nxt in (list(range(n)), [(i+1) % n for i in range(n)], [0]*n):
            # r,b,u are respectively 2,1,0 inside each branch.
            cases = [lam(1, expose(modes[i], app(2, 2, index[nxt[i]], app(shift, 0))))
                     for i in range(n)]
            rec = lam(2, app(0, *cases))
            for i, payload in product(range(n), modes):
                term = app(rec, rec, index[i], payload)
                target = expose(modes[i], app(rec, rec, index[nxt[i]], app(shift, payload)))
                for _ in range(n+3):
                    need(term[1] == payload, "lost last argument")
                    t, addr = term, ()
                    while not redex(t):
                        t, addr = t[0], addr + (0,)
                    term = one(term, addr)
                    c["head_steps"] += 1
                need(term == target and len(term) == 1, "wrong abstraction")
                c["payloads"] += 1


def actions(c):
    # The first two fields of the unrestricted reduction, over arbitrary tables.
    points = list(product(range(4), repeat=2))
    for g in product(range(4), repeat=4):
        for a in range(4):
            if g[a] != a:
                continue
            c["base_choices"] += 1
            u = {(x, y): (g[y], a) for x, y in points}
            v = {(x, y): (a, x) for x, y in points}
            for z in points:
                need(u[u[z]] == v[v[z]] == (a, a), "squares")
            for j in range(1, 7):
                for z in points:
                    w, x = z, z[0]
                    for _ in range(j):
                        w, x = u[v[w]], g[x]
                    need((w == z) == (x == z[0] and z[1] == a), "lift")
                    c["first_fields"] += 1


def check():
    c = Counter()
    graph(c)
    pending(c)
    actions(c)
    return dict(sorted(c.items()))


if __name__ == "__main__":
    result = check()
    f = root / "results/switching-rows/trace.json"
    need(result == json.loads(f.read_text()), "fixture")
    print(result)
