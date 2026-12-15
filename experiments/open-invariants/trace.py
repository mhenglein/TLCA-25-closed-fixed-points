"""Open invariant checks. Every beta contraction also uses fresh names."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
base = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O, check, one, code, head, redex, walk, A = (
    base[k] for k in ("app", "lam", "I", "K", "omega", "need", "one", "code",
                      "head", "redex", "walk", "decode"))
lift = base["old"]["lift"]


def left(g):
    return lam(2, app(1, 1, app(g, 0)))


def right(g):
    return lam(3, app(2, 2, 1, app(1, code(g), 0)))


def normal(t):
    return not any(redex(x) for _, x in walk(t))


def simplify(t):
    """Only for the test states. Leave the self step at exact Omega idle."""
    for _ in range(160):
        p = max((p for p, x in walk(t) if redex(x) and x != O), key=len, default=None)
        if p is None:
            return t
        t = one(t, p)
    raise AssertionError("UNKNOWN at state cap")


def stages(g, r):
    d, e = left(g), right(g)
    op = app(e, e, A)
    check(normal(e) and normal(A), "normal pieces")
    t = app(op, 0)
    check(head(app(d, d, 0), 2) == app(d, d, app(g, 0)), "Q unfold")
    check(head(t, 3) == app(op, app(A, code(g), 0)), "P unfold")
    check(simplify(head(t, 3)[1]) == simplify(app(g, 0)), "restore")

    states, x = set(), 0
    for _ in range(r+2):
        states.add(x)
        x = simplify(app(g, x))

    all_seen, frontier = {t}, {t}
    edges, inner = 0, 0
    for _ in range(r):
        fresh = set()
        for v in frontier:
            for p, term in walk(v):
                if not redex(term):
                    continue
                w = one(v, p)
                edges += 1
                node = v
                for i in p:
                    if len(node) == 1:
                        inner += 1
                        break
                    node = node[i]
                if w not in all_seen:
                    fresh.add(w)
        frontier = fresh
        all_seen.update(fresh)

    steps = Counter()
    for v in all_seen:
        for n in range(3*r+4):
            if len(v) == 2 and v[0] == op:
                check(simplify(v[1]) in states, "modified state")
                steps[n] += 1
                break
            v = head(v, 1)
        else:
            raise AssertionError("UNKNOWN at continuation cap")
    return dict(terms=len(all_seen), edges=edges, under_binder=inner,
                to_stage=sorted([list(x) for x in steps.items()]))


def cycle(rounds):
    # x0 = x1, x1 = x2 (lambda z.x0 z) x1, x2 = x0.
    c = [lam(3, i) for i in (2, 1, 0)]
    a, b, d = (app(2, 2, i, 0) for i in c)
    arms = [(b,), (app(d, (app(lift(a, 1), 0),), b),), (a,)]
    v = lam(2, app(0, *arms))
    check(normal(v), "half")
    results = []
    for tag in (0, I, K, O, app(O, K)):
        x, y, z = [app(v, v, i, tag) for i in c]
        args = ((app(lift(x, 1), 0),), y)
        check(head(x, 6) == y and head(y, 6) == app(z, *args)
              and head(z, 6) == x, "simultaneous substitution")
        stack = ()
        term = x
        for _ in range(rounds):
            term = head(term, 18)
            stack = args+stack
            check(term == app(x, *stack), "exposed calls")
        results.append(len(stack))
    return results


def short(k):
    h = right(I)
    code0 = app(h, h, A, I)
    values = [O]*(k-1)+[(code0,)]
    for _ in range(k-1):
        values = [app(values[1], values[0]), *values[2:], code0]
    check(one(values[0], ()) == code0 and values[1:] == [code0]*(k-1),
          "early visit")
    # With the fixed tail, take x0 = R(t) from A108 at the zero code0.
    b = lam(2, app(code0, app(1, 1, 0)))
    for tag in (I, K, O):
        x = app(b, b, tag)
        check(head(x, 2) == app(code0, x), "fixed head")
    return k-1


def actions(k):
    """Finite controls only. A row is a projection or the constant 0."""
    nfixed = nperiodic = models = 0
    for rows in product(range(k+1), repeat=k):
        models += 1
        # Predicted counts from cycles of the projection graph.
        cycles = set()
        for start in range(k):
            path, i = [], start
            while i != k and i not in path:
                path.append(i)
                i = rows[i]
            if i != k:
                cycles.add(frozenset(path[path.index(i):]))
        # Independent enumeration of all trajectories on three letters.
        fixed = periodic = 0
        for x in product(range(3), repeat=k):
            y, seen = x, set()
            while y not in seen:
                seen.add(y)
                y = tuple((y+(0,))[i] for i in rows)
            periodic += y == x
            fixed += y == x and len(seen) == 1
        check(fixed == 3**len(cycles) and periodic == 3**sum(map(len, cycles)),
              "cycle prediction")
        nfixed += fixed
        nperiodic += periodic
    return [models, nfixed, nperiodic]


def tests():
    return dict(prefixes={name: stages(g, 6)
                          for name, g in (("identity", I), ("omega", O),
                                          ("constant", (K,)), ("loop", (app(O, 0),)))},
                cycle=cycle(4), visits=[short(k) for k in range(2, 8)],
                actions=[actions(k) for k in range(1, 5)])


if __name__ == "__main__":
    result = tests()
    check(result == json.loads((root/"results/open-invariants/trace.json").read_text()),
          "output changed")
    print("PASS", result)
