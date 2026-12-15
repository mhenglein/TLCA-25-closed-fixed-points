"""Direct unshared traces for fields, independent choices and open pushes."""
from collections import Counter
import json
from pathlib import Path
import runpy


root = Path(__file__).resolve().parents[2]
lab = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O, one, need, redex = (
    lab[k] for k in ("app", "lam", "I", "K", "omega", "one", "need", "redex"))
lift = lab["old"]["lift"]
right = lam(2, 0)


def pair(a, b):
    return (app(0, lift(a, 1), lift(b, 1)),)


W = (pair(I, app(0, 0)),)
V = app(W, W)
F = (pair(V, 0),)
g = (pair(I, 0),)


def start(t):
    return (t, (), ())


def display(state, record=False):
    stack, words, pushes = [], [], []
    for time in range(300000):
        t, env, pos = state
        if record:
            words.append(pos)
        if isinstance(t, int):
            state = env[t]
            if isinstance(state, str):
                return state, [a[0] for a in stack], words, pushes, time+1
        elif len(t) == 2:
            stack.append(((t[1], env, pos+(1,)), pos, time))
            state = t[0], env, pos+(0,)
        elif not stack:
            return (t[0], env, pos+(0,)), [], words, pushes, time+1
        else:
            arg, prev, when = stack.pop()
            if record:
                pushes.append((prev, arg, time+1-when, len(stack)))
            state = t[0], (arg,)+env, pos+(0,)
    raise AssertionError("UNKNOWN at visit cap")


def opened(binder, name):
    need(not isinstance(binder, str), "expected abstraction")
    t, env, pos = binder
    return t, (name,)+env, pos


def cell(state, mark):
    binder = display(state)[0]
    name, args, *_ = display(opened(binder, mark))
    need(name == mark and len(args) == 2, "pair")
    return args[1], args[0]


def field(x, j, r):
    a = start(x)
    for i in range(j):
        a = cell(a, "y"+str(i))[1]
    state = cell(a, "a")[0]
    for i in range(r):
        state = cell(state, "b"+str(i))[1]
    return cell(state, "c")[0], a


def measured(x, j, r, body=False):
    state, _ = field(x, j, r)
    if body:
        state = opened(display(state)[0], "x")
    out, args, word, pushes, _ = display(state, True)
    need(not args and (out == "x" if body else not isinstance(out, str)), "field")
    return word, pushes


def contract_head(t):
    a, p = t, ()
    while not redex(a):
        a, p = a[0], p+(0,)
    return one(t, p)


def missed():
    update = (app(3, app(3, app(2, 0))),)
    d = lam(4, pair(pair(2, V), app(3, 3, update, 1, 0)))
    checked = lookups = tags = 0
    for tag in (I, O):
        x = app(d, d, I, I, app(O, tag))
        a = x
        for _ in range(4):
            a = contract_head(a)
        # λk.k (pair I V) (d d (λx.I(I(I x))) I (Ω tag)).
        for _ in range(3):
            a = one(a, (0, 1, 0, 0, 1, 0))
        need(a == pair(one(V, ()), x), "fixedness")
        for j in range(13):
            _, layer = field(x, j, 0)
            pushes = display(layer, True)[3]
            need(len(pushes) == 4, "setup count")
            _, arg, length, level = pushes[-1]
            while isinstance(arg[0], int):
                arg = arg[1][arg[0]]
            need((length, level, arg[0]) == (j+8, 0, app(O, tag)), "tag")
            tags += 1
            word, visits = measured(x, j, 0, True)
            # The three applications in the update function are u, u and w.
            # Inspect the operator syntactically at the original push.
            counts = Counter()
            for p, operand, size, _ in visits:
                node = x
                for i in p:
                    node = node[i]
                if node != (3, 0):
                    continue
                counts[size] += 1
                checked += 1
                if j <= 7:
                    y, args, *_ = display(operand)
                    need(y == "x" and not args, "operand not fresh x")
                    lookups += 1
            need(counts == Counter({a+3: 2**(j-a-1) for a in range(j)}), "cost profile")
    return dict(tag_layers=tags, w_pushes=checked, direct_operands=lookups)


def driver(m, f):
    a = 0
    for _ in range(m):
        a = app(1, a)
    c = lam(2, app(0, app(lift(f, 2), app(1, 1, (a,)))))
    return app(c, c, I)


def overhead(m, limit):
    # f is a free variable in c c I. A visit to it ends the segment.
    state, values = (driver(m, 0), ("f",), ()), []
    t = 3
    for j in range(limit):
        name, args, _, _, elapsed = display(state)
        need(name == "f" and len(args) == 1, "productivity")
        values.append(elapsed-2)
        need(elapsed-2 == 5+j+t, "dispatch recurrence")
        t = 3+m*(1+t)
        state = args[0]
    return values


def zipper(n):
    tail = V
    for i in range(n):
        tail = pair(app(i, K), tail)
    args = [app(i, right) for i in reversed(range(n))]
    a = lam(n+1, pair(tail, app(n, n, *args)))
    return app(a, a)


def words(z, values, j, r, body):
    return measured(app(z, *values), j, r, body)[0]


def powers(p, n, v):
    for _ in range(n):
        v = app(p, v)
    return v


def independent():
    total = work = hits = 0
    for rates, stop in (((1,), 12), ((2, 3), 9), ((4, 2, 3), 7)):
        n = len(rates)
        z = zipper(n)
        d = [overhead(m, stop) for m in rates]
        programs = [driver(m, g) for m in rates]
        paths = [(0,)*(n-i-1)+(1,) for i in range(n)]
        for r in range(n+1):
            for body in (False, True):
                costs, c = [], []
                for j in range(stop):
                    a = words(z, [V]*n, j, r, body)
                    b = words(z, [app(g, V)]*n, j, r, body)
                    exterior = sum(all(p[:len(q)] != q for q in paths) for p in a)
                    costs.append(sum(sum(p == q or p[:len(q)+1] == q+(0,) for q in paths)
                                     for p in b))
                    c.append([b.count(q) for q in paths])
                    prefix = words(z, [powers(g, j+1, O)]*n, j, r, body)
                    for q in paths:
                        terminal = q+(1,)*(j+1)
                        need(all(p[:len(terminal)] != terminal for p in prefix), "terminal")
                    estimate = exterior+sum(costs)
                    need(len(prefix) == estimate, "ordinary count")
                    for k in range(j+1):
                        for i, q in enumerate(paths):
                            need(c[j-k][i] == prefix.count(q+(1,)*k), "root counts")
                            estimate += c[j-k][i]*d[i][k]
                            hits += c[j-k][i]
                    actual = words(z, programs, j, r, body)
                    need(len(actual) == estimate, "choice convolution")
                    total += 1
                    work += len(actual)
    return dict(segments=total, actual_visits=work, calls=hits)


def coupled():
    # Both operations take both coordinates, preserving the opposite tail.
    roles = ((0, 1), (1,))
    ops = tuple(lam(2, pair(I, i)) for i in (0, 1))
    a = lam(3, pair(pair(app(1, K), pair(app(0, K), V)),
                    app(2, 2, app(0, right), app(1, right))))
    z = app(a, a)
    d = (pair(*(app(v, app(0, 0, K), app(0, 0, right)) for v in ops)),)
    answers = [app(d, d, k) for k in (K, right)]

    def ordinary(j):
        states = [O, O]
        for _ in range(j+1):
            states = [app(v, *states) for v in ops]
        return states

    def split(word):
        blocks = {}
        for pos in word:
            i = -1
            last = None
            while True:
                k = next((k for k, p in enumerate(roles) if pos[:len(p)] == p), None)
                if k is None:
                    break
                i, last = i+1, k
                pos = pos[len(roles[k]):]
            blocks.setdefault(i, []).append((last, pos))
        return blocks

    checks = compared = 0
    for r in range(3):
        for body in (False, True):
            control = []
            for j in range(9):
                test = split(words(z, [app(op, V, V) for op in ops], j, r, body))
                control.append(test.get(0, []))
                values = ordinary(j)
                raw = words(z, values, j, r, body)
                blocks = split(raw)
                need(j+1 not in blocks, "used coupled terminal")
                for i in range(j+1):
                    need(blocks.get(i, []) == control[j-i], "changed block word")
                    compared += len(control[j-i])
                exterior = split(words(z, [V, V], j, r, body)).get(-1, [])
                need(blocks.get(-1, []) == exterior, "outside")
                actual = words(z, answers, j, r, body)
                need(len(actual) >= len(raw), "prefix insertion")
                checks += 1
    return dict(segments=checks, compared_visits=compared)


def splits():
    def p(u, s):
        return pair(pair(app(u, K), V), p(app(u, right), s-1)) if s else u

    def carry(u, s):
        return pair(app(u, K), carry(app(u, right), s-1)) if s > 1 else p(u, 1)

    output = []
    for s in range(1, 6):
        outer = (p(0, s),)
        inner = (pair(I, carry(0, s)),)
        # Q = g^s. Here P Q = F^s, G Q = Q F and P G = F P.
        checks, largest, active = 0, 0, set()
        for r in (0, 1, 3):
            for body in (False, True):
                prev = None
                for j in range(s, s+13):
                    k = j-s
                    raw = app(outer, powers(inner, j+1, O))
                    v, _ = measured(raw, j, r, body)
                    base = (1,)*(k+1)
                    terminal = (1,)*(j+2)
                    need(all(p[:len(base)] == base and p != base and
                             p[:len(terminal)] != terminal for p in v), "split support")
                    normalized = [p[len(base):] for p in v]
                    need(prev is None or prev == normalized, "shifted word")
                    prev = normalized
                    largest = max(largest, len(v))
                    for i in range(j+1):
                        multiplicity = v.count((1,)*(i+1))
                        if r == 0 and not body:
                            need(multiplicity == int(j-i < s), "sharp multiplicity")
                        if multiplicity:
                            active.add(j-i)
                    checks += 1
        output.append([s, checks, largest, sorted(active)])
    return output


def tests():
    return dict(missed=missed(), independent=independent(), coupled=coupled(), splits=splits())


if __name__ == "__main__":
    evidence = tests()
    need(evidence == json.loads((root/"results/arbitrary-factors/trace.json").read_text()), "stale")
    print("PASS", evidence)
