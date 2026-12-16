"""Check finite fragments of the passive recursion argument."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
probe = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, need, one, walk, redex, I, K, omega = (
    probe[k] for k in ("app", "lam", "need", "one", "walk", "redex", "I", "K", "omega"))
lift = probe["old"]["lift"]
E = lam(2, app(1, 1, 0, 1))
release = lam(3, app(0, 2))


def pair(a, b):
    return lam(1, app(0, lift(a, 1), lift(b, 1)))


def check_release():
    def gate(tag, t):
        w = lam(1, app(release, 0, tag, lift(t, 1)))
        for p in ((0, 0, 0), (0, 0), (0,)):
            w = one(w, p)
        return w

    runs = 0
    for tag, x, y in product([I, K, E], [0, I, omega], [1, K, app(omega, I)]):
        t = pair(x, y)
        need(one(gate(tag, t), (0,)) == t, "release on open pair")
        runs += 1
    # Without the pair hypothesis this can be an eta expansion.
    bad = gate(I, 0)
    need(bad == lam(1, app(1, 0)) and bad != 0, "lost eta control")
    return dict(cases=runs, steps=runs * 4 + 3)


def grammar(t):
    if t == app(E, E):
        return True
    if not isinstance(t, tuple) or len(t) != 1:
        return False
    u, j = t[0], 0
    while isinstance(u, tuple) and len(u) == 2 and u[1] == E:
        j += 1
        u = u[0]
    return (j > 0 and isinstance(u, tuple) and len(u) == 2
            and u[1] == 0 and grammar(u[0]))


def free(t, depth=0):
    if isinstance(t, int):
        return t == depth
    return any(free(u, depth + (len(t) == 1)) for u in t)


def check_layers(bound):
    # Transient duplication and an internal copy of E E in the state.
    inner = app(E, E, 0)
    r = app(K, inner, inner)
    row, seen, steps = {app(E, E, r)}, set(), 0
    for depth in range(bound + 1):
        new = set()
        seen.update(row)
        for t in row:
            u = t
            while u[1] == E:
                u = u[0]
            need(grammar(u[0]), "invalid spine")
            need(free(u[1]), "erased input")
            if depth < bound:
                for p, v in walk(t):
                    if redex(v):
                        new.add(one(t, p))
                        steps += 1
        row = new - seen
    return dict(depth=bound, states=len(seen), steps=steps)


def connected(edges, x, y):
    reach = {x}
    while True:
        more = reach | {b for e in edges if reach.intersection(e) for b in e}
        if reach == more:
            return y in reach
        reach = more


def check_packets():
    # Three records, two premise bits per side. Compare full reachability
    # with activating an edge only on equality of the premises.
    steps, examples = 0, 0
    for sides in product(range(4), repeat=6):
        raw, paid, unsafe = [], [], []
        for m in range(3):
            p, q = sides[2*m:2*m+2]
            if p == q:
                paid.append((m, m+1))
            raw.extend(((m, (m, p)), (m+1, (m, q))))
            unsafe.extend(((m, (p,)), (m+1, (q,))))
        for i in range(4):
            for j in range(i):
                expected = connected(paid, i, j)
                need(connected(raw, i, j) == expected, "packet detour")
                examples += connected(unsafe, i, j) != expected
                steps += 1
    need(examples > 0, "missing address control")
    return dict(comparisons=steps, wrong_without_address=examples)


if __name__ == "__main__":
    print(json.dumps(dict(release=check_release(), layers=check_layers(6),
                          packets=check_packets()), sort_keys=True, indent=2))
