"""Two weak-head evaluators and complete-development controls, using de Bruijn terms."""
from functools import lru_cache
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
lab = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O, one, walk, redex, need = (
    lab[k] for k in ("app", "lam", "I", "K", "omega", "one", "walk", "redex", "need"))
lift = lab["old"]["lift"]


class Limit(Exception):
    pass


def machine(t, path, cap=300000):
    """Closure cost and levels. The optional ('level', j, t) marks template entry."""
    env, stack, level, out, fresh = (), [], -1, [], 0
    for index in path:
        cost, visits, entries = 0, {}, {}
        while True:
            if cost >= cap:
                raise Limit
            if isinstance(t, tuple) and len(t) == 3:
                _, level, t = t
                entries[level] = entries.get(level, 0) + 1
            cost += 1
            visits[level] = visits.get(level, 0) + 1
            if isinstance(t, int):
                v = env[t]
                if isinstance(v, int):
                    out.append(((v, len(stack)), cost, visits, entries))
                    if index >= len(stack):
                        return out
                    t, env, level = stack[-1-index]
                    stack = []
                    break
                t, env, level = v
            elif len(t) == 2:
                stack.append((t[1], env, level))
                t = t[0]
            elif stack:
                t, env = t[0], (stack.pop(),) + env
            else:
                out.append(("lambda", cost, visits, entries))
                t, env = t[0], (fresh,) + env
                fresh += 1
                break
    return out


def explicit(t, path, cap=300):
    """No environment. Insert a marked jump at every substituted variable."""
    def plug(body, arg, k=0):
        if isinstance(body, int):
            if body == k:
                return ("jump", lift_jump(arg, k), None)
            return body - (body > k)
        if len(body) == 3:
            return ("jump", plug(body[1], arg, k), None)
        return tuple(plug(x, arg, k+(len(body) == 1)) for x in body)

    def lift_jump(x, n, k=0):
        if not n:
            return x
        if isinstance(x, int):
            return x if x < k else x+n
        if len(x) == 3:
            return ("jump", lift_jump(x[1], n, k), None)
        return tuple(lift_jump(y, n, k+(len(x) == 1)) for y in x)

    out, depth = [], 0
    for index in path:
        todo = []
        for cost in range(1, cap+1):
            if isinstance(t, int):
                out.append(((depth-1-t, len(todo)), cost))
                if index >= len(todo):
                    return out
                t = todo[-1-index]
                break
            if len(t) == 3:
                t = t[1]
            elif len(t) == 2:
                todo.append(t[1])
                t = t[0]
            elif todo:
                t = plug(t[0], todo.pop())
            else:
                out.append(("lambda", cost))
                depth += 1
                t = t[0]
                break
        else:
            raise Limit
    return out


def basic(t, path, cap=300000):
    return [x[:2] for x in machine(t, path, cap)]


def power(m, u):
    x = 0
    for _ in range(m):
        x = app(u+1, x)
    return (x,)


def wrap(x):
    return (app(0, lift(x, 1)),)


def example(m, persistent):
    if persistent:
        d = lam(3, app(0, wrap(app(2, 2, 1, power(m, 0)))))
        c = lam(2, app(0, wrap(app(d, d, 1, power(m, 0)))))
        return app(c, app(O, app(I, I)), I)
    d = lam(2, app(0, wrap(app(1, 1, power(m, 0)))))
    return app(d, d, I)


def weighted(f, m):
    def gate(t, k):
        if isinstance(t, int):
            a = t
        else:
            a = tuple(gate(x, k+(len(t) == 1)) for x in t)
        return app(k, a)
    rec = app(1, 1, power(m, 0))
    d = lam(2, app(0, app(gate(f, 0), app(0, rec))))
    need(not any(redex(u) for _, u in walk(d)), "half is not normal")
    return app(d, d, I)


def counts():
    @lru_cache(maxsize=None)
    def terms(n, depth):
        if n == 1:
            return tuple(range(depth))
        lambdas = [(x,) for x in terms(n-1, depth+1)]
        products = [(x, y) for i in range(1, n-1)
                    for x in terms(i, depth) for y in terms(n-1-i, depth)]
        return tuple(lambdas + products)

    tested = segments = sharp = 0
    for n in range(2, 9):
        for t in terms(n, 0):
            for pos, node in walk(t):
                if not redex(node):
                    continue
                r = one(t, pos)
                for path in ([0]*5, [1]*5):
                    before, after = basic(t, path, 120), basic(r, path, 120)
                    need(before == explicit(t, path) and after == explicit(r, path),
                         "explicit lookup costs")
                    need(len(before) == len(after), "different paths")
                    for (a, x), (b, y) in zip(before, after):
                        need(a == b and y <= x <= 4*y, "local contraction bound")
                        sharp += x == 4*y
                        segments += 1
                    tested += 1
    return dict(local_paths=tested, local_segments=segments, sharp=sharp)

def gates():
    fns = [lam(2, app(0, app(1, app(1, lam(3, 0))))), K, (app(0, I, I),), lam(2, app(0, 1, 1)),
           lam(2, app(0, app(I, 1))), lam(3, app(0, 1, app(2, app(2, 1))))]
    # The first operator enters two copies of its argument in one segment.
    tests = [(lambda x: app(x, I), [0]),
             (lambda x: x, [0]*12),
             (lambda x: app(K, x, O), [1]*12),
             (lambda x: app(x, I), [1, 1, 0, 1, 0, 1]),
             (lambda x: app(lam(2, app(0, 1, 1)), x), [0]*8)]
    used = missing = segments = repeated = 0
    for f in fns:
        need(lift(f, 1) == f, 'open operator')
        t = O
        for j in reversed(range(9)):
            t = ("level", j, app(f, t))
        for ctx, p in tests:
            try:
                plain = machine(ctx(t), p, 200)
            except Limit:
                missing += 1
                continue
            for m in (2, 3, 5):
                active = basic(ctx(weighted(f, m)), p, 5000000)
                need(len(active) == len(plain), "simulation length")
                charges = [4]
                for _ in range(9):
                    charges.append(4 + m*charges[-1])
                for (action, cost, freq, entries), (q, z) in zip(plain, active):
                    predicted = cost + sum(v*charges[j] for j, v in freq.items() if j >= 0)
                    predicted += sum(e*(4+j+(charges[j-1] if j else 0))
                                     for j, e in entries.items())
                    need(q == action and z == predicted, "visit decomposition")
                    segments += 1
                    repeated += any(i > 1 for i in entries.values())
                used += 1
    return dict(simulations=used, unavailable_or_capped=missing,
                simulated_segments=segments, repeated_entries=repeated)


def controls():
    contractions = rounds = paths = 0

    def dev(t):
        nonlocal contractions, rounds
        positions = [p for p, u in walk(t) if redex(u)]
        for p in sorted(positions, key=len, reverse=True):
            t = one(t, p)
            contractions += 1
        rounds += 1
        return t

    rows = []
    for persistent in (False, True):
        for m in (2, 3, 4, 5):
            x = example(m, persistent)
            first = dev(x)
            r = dev(first)
            need(dev(r) == wrap(r), "full development does not give a layer")
            visits = basic(x, [0]*14)
            need(visits[:6] == explicit(x, [0]*6, 5000), "unary path replay")
            for j in range(7):
                charge = 4*sum(m**i for i in range(j+1))
                # See the binder, then the head variable of that layer.
                k = 2*j
                need(visits[k][0] == "lambda" and visits[k+1] == ((j, 1), 2),
                     "wrong unary display")
                expected = charge + 5 + j
                if persistent:
                    expected += 1 if j else 0
                need(visits[k][1] == expected,
                     f"layer {persistent=} {m=} {j=} {visits[k]=} {expected=}")
                paths += 1
            rows.append([int(persistent), m, sum(y for _, y in visits)])
    return dict(development_steps=contractions, complete_rounds=rounds, layers=paths,
                seven_layer_visits=rows)


def trace():
    return {**counts(), **gates(), **controls()}


if __name__ == "__main__":
    out = root / "results/pointed-tests/trace.json"
    result = trace()
    print(json.dumps(result, sort_keys=True))
    need(result == json.loads(out.read_text()), "stored result differs")
