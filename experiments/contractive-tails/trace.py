"""Direct reductions of classifier forests and a bounded open-power check."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
model = runpy.run_path(str(root / "experiments/divergent-cost/trace.py"))
app, lam, I, K, O, one, redex, walk, need = (
    model[k] for k in ("app", "lam", "I", "K", "O", "one", "redex", "walk", "need"))
lift = model["lab"]["old"]["lift"]


def numeral(j):
    t = 0
    for _ in range(j):
        t = app(1, t)
    return lam(2, t)


def succ(t):
    return lam(2, app(1, app(lift(t, 2), 1, 0)))


def constructors(constant=False):
    # Normally E(s) = D(s) = s. The constant control has E(s) = D(s) = K.
    x, y = (K, K) if constant else (2, 0)
    f = lam(5, app(4, 4, 3, 2, app(5, x),
                   app(4, 4, 3, succ(2), 1, app(3, 4, 3, succ(2)), 0)))
    g = lam(3, app(2, 2, 1, succ(0), app(3, y),
                   app(1, 2, 1, succ(0)), app(1, 2, 1, 0)))
    need(not any(redex(u) for t in (f, g) for _, u in walk(t)), "generator redex")

    def tail(j):
        return app(g, f, g, numeral(j))

    def forest(j, payload, right=None):
        return app(f, f, g, numeral(j), app(0, payload), tail(j) if right is None else right)

    return forest, tail


def expose(t):
    u, p = t, ()
    while isinstance(u, tuple) and len(u) == 2:
        u, p = u[0], p+(0,)
    need(p and isinstance(u, tuple), "no head lambda")
    return one(t, p[1:]), len(p)


def expand(t, j, expected):
    for n in range(expected, 0, -1):
        t, arity = expose(t)
        need(arity == n, "block arity")
    target = succ(numeral(j))
    while True:
        p = next((p for p, v in walk(t) if v == target), None)
        if p is None:
            return t
        t = one(t, p+(0, 0, 1, 0))
        t = one(t, p+(0, 0, 1))


def blocks():
    forest, tail = constructors()
    count = carried = 0
    for j in range(5):
        need(expand(tail(j), j, 3) == app(forest(j+1, numeral(j)), tail(j)), "G")
        for value in (K, I, O):
            r = tail(j)
            for _ in range(3):
                want = forest(j, numeral(j), app(forest(j+1, value), r))
                got = expand(forest(j, value, r), j, 5)
                need(got == want, "H")
                # Use an abstraction on the stored payload, then apply it
                # under the original outer binder with the same letter.
                with_call = forest(j, numeral(j), app((forest(j+1, value),), 0, r))
                need(one(with_call, (1, 0)) == got, "reinserted tail classifier")
                r = app(forest(j+1, I), r)
                count += 1
        # Repeatedly stop under the pending numeral binder of G.
        t = tail(j)
        for depth in range(5):
            before = t[0][1]
            need(before == lift(tail(j)[0][1], depth), "lost g argument")
            t, n = expose(t)
            need(n == 3 and t[0][1] == before, "first contraction of G")
            t, n = expose(t)
            need(n == 2, "pending index")
            t = t[0][0][1]
            need(t[1] == 0, "right child under index binder")
            # The free head letter is one binder further away.
            jtail = lift(tail(j)[0], depth+1)
            need(t[0] == jtail, "carried G")
            carried += 1
    return {"moved_payloads": count, "pending_children": carried}


def control():
    forest, _ = constructors(True)
    target = (forest(0, K),)
    erase = (app(1, K),)
    t = one(app(target, erase), ())
    k = 0
    while True:
        p = next((p for p, u in walk(t) if redex(u) and u[0] == lift(erase, sum_depth(t, p))), None)
        if p is None:
            break
        t = one(t, p)
        k += 1
    need((t,) == target and k > 0, "constant-list control")
    return {"constant_rewrites": k}


def sum_depth(t, p):
    d = 0
    for i in p:
        d += len(t) == 1
        t = t[i]
    return d

def normalize(t):
    for step in range(26):
        p = next((p for p, u in walk(t) if redex(u)), None)
        if p is None:
            return t
        if step == 25 or sum(1 for _ in walk(t)) > 1000:
            return None
        t = one(t, p)


def powers():
    # One argument and one rigid parameter. The free argument is index 0.
    goals = (0, lam(1, app(1, 0)), lam(1, app(1, lam(1, app(1, 0)))))
    hits = [0, 0, 0]
    tested = unknown = 0
    for n in range(1, 9):
        for body in model["terms"](n, 2):
            f = lift((body,), 1)
            t = app(f, 0)
            direct = normalize(t)
            need(direct == normalize(body), "parameter binding")
            for _ in range(2):
                tested += 1
                t = app(f, t)
                nf = normalize(t)
                if nf is None:
                    unknown += 1
                elif nf in goals:
                    need(direct == nf, "unexpected root")
                    hits[goals.index(nf)] += 1
    # Check the three exact targets separately through power five.
    for body in goals:
        t = 0
        for _ in range(5):
            t = app(lift((body,), 1), t)
            need(normalize(t) == body, "exceptional power")
    return dict(tested_powers=tested, target_hits=hits, unknown=unknown)


def tests():
    return {**blocks(), **control(), **powers()}


if __name__ == "__main__":
    out = root / "results/contractive-tails/trace.json"
    result = tests()
    print(json.dumps(result, sort_keys=True))
    need(result == json.loads(out.read_text()), "stored result differs")
