"""Literal controls, with both named and indexed β-replay. No equivalence oracle."""
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
lib = runpy.run_path(str(root / "experiments/changing-arguments/trace.py"))
app, lam, I, K, O, check, one, redex, walk, fresh, erase, develop = (
    lib[k] for k in ("app", "lam", "I", "K", "O", "check", "one", "redex",
                      "walk", "fresh", "erase", "develop"))
subst = lib["engine"]["base"]["subst"]


def star(t):
    if isinstance(t, int):
        return t
    children = tuple(star(x) for x in t)
    if redex(t):
        return subst(children[0][0], children[1])
    return children


def full(t):
    r = star(t)
    check(erase(develop(fresh(t))) == r, "parallel and sequential developments")
    return r


def parallel(t):
    if isinstance(t, int):
        return {t}
    if len(t) == 1:
        return {(u,) for u in parallel(t[0])}
    out = set()
    for l in parallel(t[0]):
        for r in parallel(t[1]):
            out.add((l, r))
            if redex(t):
                out.add(subst(l[0], r))
    return out


def triangle(terms):
    pairs = 0
    for t in terms:
        # Include the second round to cover contractions newly enabled by the first.
        for x in parallel(t):
            target = full(x)
            for y in parallel(x):
                check(target in parallel(y), "triangle")
                pairs += 1
    return pairs


def tree():
    j = (app(O, app(0, 0), app(0, 0)),)
    b = app(j, j)
    f = (app(O, b, 0),)
    p = (app(O, b, app(0, 0)),)
    a = app(p, p)
    check(one(a, ()) == one(app(f, a), ()), "fixed A")
    check(one(b, ()) == one(app(f, b), ()), "fixed B")
    g = lam(2, app(O, b, app(1, 1, 0)))
    for t in (I, K, O, b):
        y = app(g, g, t)
        check(one(one(y, (0,)), ()) == one(app(f, y), ()), "fixed stream")
    counts = []
    seed = b
    for n in range(5):
        row = []
        term = seed
        for m in range(4):
            leaves = [path for path, t in walk(term) if t == b]
            check(len(leaves) == (n+1)*2**m, "all leaves accounted for")
            if m:
                check(all(all(i == 1 or path[k:k+2] == (0, 1)
                              for k, i in enumerate(path)) for path in leaves),
                      "paths through rigid branches only")
                for path in leaves:
                    x = term
                    while path:
                        check(x[0][0] == O, "wrong rigid head")
                        if path[0] == 1:
                            x, path = x[1], path[1:]
                        else:
                            x, path = x[0][1], path[2:]
                    check(x == b, "leaf")
            row.append(len(leaves))
            if m < 3:
                term = full(term)
        counts.append(row)
        seed = app(f, seed)
    # Exact parallel join costs are proved by spine depth in the note.
    # Check the actual raw witnesses, only developing the rightmost leaf.
    y, z = b, b
    depths = []
    for n in range(7):
        t = y
        for i in reversed(range(n)):
            t = one(t, (1,)*i)
        check(t == z, "right spine endpoint")
        depths.append(n)
        y = app(f, y)
        z = one(z, (1,)*n)
    return counts, depths


def tests():
    counts, depths = tree()
    duplicate = (app(0, 0),)
    pairs = triangle([app(I, I, K), app(K, app(I, K), O),
                      app(duplicate, app(I, K)), app(I, 0, I),
                      (app(duplicate, app(I, 0)),)])
    # An identity chain contracts together. Reading it as sequential delays
    # would give a false positive lower bound for a directed comparison.
    x = K
    for _ in range(16):
        x = app(I, x)
    check(full(x) == K, "nested identity chain")
    return {"parallel_pairs": pairs, "layers_by_developments": counts,
            "spine_witness_lengths": depths, "identities_in_one_round": 16,
            "inactive_control": lib["dormant"]()}


if __name__ == "__main__":
    result = tests()
    recorded = json.loads((root / "results/replication-rate/trace.json").read_text())
    check(recorded == result, "record mismatch")
    print("PASS", result)
