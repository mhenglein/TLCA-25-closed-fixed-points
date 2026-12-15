"""Bounded controls for moving-fields.md, using the two contraction checkers."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
prev = runpy.run_path(str(root / "experiments/cyclic-quotients/trace.py"))
(app, lam, I, K, O, need, one, head, redex, walk, rotate, control, tuple_of,
 expose, half, checked, dev, subst) = (prev[k] for k in (
     "app", "lam", "I", "K", "O", "check", "one", "head", "redex", "walk",
     "rotate", "control", "tuple_of", "expose", "half", "round_checked",
     "dev", "subst"))


def closed(t, d=0):
    if isinstance(t, int):
        return t < d
    return all(closed(u, d + (len(t) == 1)) for u in t)


def change(t, before, after):
    if t in before:
        return after[before.index(t)]
    if isinstance(t, int):
        return t
    return tuple(change(u, before, after) for u in t)


def inspect(m, decoded, depth):
    # Ω applied to distinct normal tags. Contractions in the fields stutter.
    word = [app(O, lam(i + 1, 0)) for i in range(m)]
    other = [app(I, lam(i + 2, 1)) for i in range(m)]
    d, a = control(m, decoded)
    node = app(d, d, a, tuple_of(word))
    frontier, seen = {node}, {node}
    edges = proper = charges = 0
    for level in range(depth + 1):
        nxt = set()
        for t in frontier:
            parts = list(walk(t))
            slots = [p for p, u in parts if u in word]
            need(len(slots) == m, "number of slots")
            read, _ = expose(t[1])
            shifts = [i for i in range(m) if read == tuple_of(rotate(word, i))]
            need(len(shifts) == 1, "wrong reading")
            altered, _ = expose(change(t[1], word, other))
            need(altered == tuple_of(rotate(other, shifts[0])), "changed order")
            for p, u in parts:
                if redex(u) and level < depth:
                    edges += 1
                    nxt.add(one(t, p))
                if not p or any(p[:len(q)] == q for q in slots) or not closed(u):
                    continue
                proper += 1
                for h in range(30):
                    if len(u) == 1:
                        charges += h
                        break
                    u = head(u, 1)
                else:
                    raise AssertionError("UNKNOWN at binder cap")
        frontier = nxt - seen
        seen |= nxt
    return dict(states=len(seen), edges=edges, proper=proper, headSteps=charges)


def nested(decoded, t):
    d, a = control(4, decoded)

    def r(*fields):
        return app(d, d, a, tuple_of(fields))

    def tree(z):
        return r(I, r(z, O, z, I), K, I)

    # Guard the actual application F z, not its reduct.
    body = app((tree(0),), 0)
    n = 1
    b = 2*n + 11

    def solution(label):
        j = half(body, n, label)
        return app(j, j)

    term = solution(t)
    steps = 0
    for _ in range(b):
        term, charge = checked(term)
        steps += charge
        t = dev(t)
    end = solution(t)
    need(term == subst(body, end), "literal F step")
    need(one(term, ()) == tree(end), "two displayed levels")
    # Explicit open unfolding before filling the terminal.
    term = one(app((tree(0),), body), ())
    need(term == tree(body), "first open copy")
    positions = [p for p, u in walk(term) if redex(u) and u[0] == (tree(0),)]
    need(len(positions) == 2, "second open copies")
    for p in positions:
        term = one(term, p)
    need(term == tree(tree(0)), "four open levels")
    need(subst(term, end) == tree(tree(end)), "slow terminal")
    return steps


def check():
    return dict(depth=5, sites=[inspect(m, flag, 5) for m in (2, 4)
                                for flag in (False, True)],
                charges=[nested(flag, t) for flag in (False, True)
                         for t in (I, app(I, K), O)])


if __name__ == "__main__":
    result = check()
    need(result == json.loads((root / "results/moving-fields/trace.json").read_text()),
         "output changed")
    print("PASS", result)
