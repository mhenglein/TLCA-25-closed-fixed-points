"""Compare the four-layer test with explicit beta paths in both rows."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
m = runpy.run_path(str(root / "experiments/diagonal-choices/trace.py"))
app, lam, I, O, walk, redex, one, need, nodes, at = (
    m[k] for k in ("app", "lam", "I", "O", "walk", "redex", "one", "need", "nodes", "at"))
lab = m["old"]["lab"]
lift = lab["old"]["lift"]


def block(t, mode, depth=0):
    return (app(0, lift(t, 1)),) if mode else app(depth, t)


def half(mode, argument=0):
    return (block(app(0, argument), mode, 1),)


class Bad(Exception):
    pass


def run(state, limit, log=None, pairs=None):
    stack = []
    for i in range(1, limit+1):
        t, env, pos = state
        if log is not None and not stack:
            log.append(pos)
        if isinstance(t, int):
            state = env[t]
            if isinstance(state, str):
                return state, stack, i
        elif len(t) == 2:
            left, right = (t[0], env, pos+(0,)), (t[1], env, pos+(1,))
            if pairs is not None and not stack:
                pairs.append((left, right))
            stack.append(right)
            state = left
        elif stack:
            state = t[0], (stack.pop(),)+env, pos+(0,)
        else:
            return (t[0], env, pos+(0,)), [], i
    raise Bad("budget")


def open_lam(display, name):
    if isinstance(display, str):
        raise Bad("missing binder")
    t, env, pos = display
    return t, (name,)+env, pos


def layer(state, mode, limit, k, pairs=None, log=None):
    a, stack, cost = run(state, limit, log, pairs)
    if mode:
        a, stack, c = run(open_lam(a, k), limit, log)
        cost += c
    elif pairs is not None:
        pairs.pop()   # the push surviving at f
    if a != (k if mode else "f") or len(stack) != 1:
        raise Bad("shape")
    return stack[0], cost


def test_half(state, mode, budget):
    try:
        display, _, _ = run(state, budget)
        u, _ = layer(open_lam(display, "x"), mode, budget, "k")
        a, stack, _ = run(u, budget)
        if a != "x" or len(stack) != 1:
            return False
        b, stack, _ = run(stack[0], budget)
        return b == "x" and not stack
    except Bad:
        return False


def layers(x, mode, n):
    state, out = (x, () if mode else ("f",), ()), []
    for j in range(n):
        log, pairs = [], []
        state, cost = layer(state, mode, 50000, "k"+str(j), pairs, log)
        out.append((tuple(log), pairs, cost))
    return out


def bit(records, mode, j, width=4):
    budget = sum(r[2] for r in records[j:j+width])
    return sum(all(test_half(u, mode, budget) for u in pair)
               for pair in records[j][1])


def first_head(t):
    p = ()
    while not redex(t):
        need(isinstance(t, tuple) and len(t) == 2, "no head step")
        t, p = t[0], p+(0,)
    return p


def oracle(t, mode, j):
    # Independent syntax-based reduction to the requested literal target.
    # Use only for samples with an explicit finite positive certificate.
    goal = app(half(mode), half(mode))
    for _ in range(j):
        goal = block(goal, mode)
    steps = 0
    for _ in range(j):
        if mode:
            while len(t) == 2:
                t, steps = one(t, first_head(t)), steps+1
            t = t[0]
        while not (len(t) == 2 and t[0] == 0):
            t, steps = one(t, first_head(t)), steps+1
        t, goal = t[1], goal[0][1] if mode else goal[1]
    while t != goal:
        # Normalize both children when they are known to give the halves.
        p = next(p for p, a in walk(t) if p and redex(a))
        t, steps = one(t, p), steps+1
        need(steps <= 3000, "positive path cap")
    return steps


def local():
    checks = paths = steps = 0
    examples = []
    for mode in (False, True):
        d = half(mode)
        for h in range(26):
            arg = 0
            for _ in range(h):
                arg = app(I, arg)
            q = half(mode, arg)
            x = app(d, q)
            rec = layers(x, mode, 9)
            if h == 25:
                need(not bit(rec, mode, 0, 3), "three layers should time out")
            for j in range(6):
                need(bit(rec, mode, j) > 0, "missed witness")
                steps += oracle(x, mode, j)
                paths += 1
            # Also force arbitrary many initial layers with no witness.
            y = app(d, d)
            for _ in range(h):
                y = block(y, mode)
            rs = layers(y, mode, h+5)
            for j in range(h+2):
                need(bool(bit(rs, mode, j)) == (j >= h), "onset")
                checks += 1
            wrapped = d
            for _ in range(h):
                wrapped = (app(lift(wrapped, 1), 0),)
            count = bit(layers(app(wrapped, d), mode, 4), mode, 0)
            need(count == h+1, "multiplicity")
        other = app(d, half(mode, lift(d, 1)))
        alt = layers(other, mode, 7)
        out = [bit(alt, mode, j) for j in range(4)]
        need(out == [0, 0, 0, 1], "late recovery")
        examples.append(dict(wrapper=mode, late=out, max_calls=count))
    return dict(onset_tests=checks, finite_paths=paths, lifted_steps=steps, examples=examples)


def maps(t, path):
    # Reconstruct height-zero columns, deleting just the prepended pop.
    cols = {p: (p,) for p in nodes(t)}
    for p in path:
        t, step = m["word"](t, p)
        need(step[p][:2] == [p, p+(0,)], "head pair")
        del step[p][1]
        cols = {q: tuple(m["expand"](cols, w)) for q, w in step.items()}
    return t, cols


def expansions(R, S, w, start=0, target=(), matches=()):
    if start == len(w):
        if len(target) == len(w):
            yield (target, matches)
        return
    for i in R:
        n = start+len(R[i])
        if w[start:n] == R[i] and len(target)+len(S[i]) <= len(w):
            tail = target+S[i]
            yield from expansions(R, S, w, n, tail, matches+((n-1, len(tail)-1),))


def graph(R, S, initial):
    todo, done = {initial}, {}
    while todo:
        w = todo.pop()
        edges = list(expansions(R, S, w))
        done[w] = edges
        todo.update(y for y, _ in edges if y not in done)
        need(len(done) <= 100, "graph cap")
    reachable = {(w, a) for w in done for y, f in done[w] if y == w
                 for a, b in f if a == b}
    while True:
        more = {(w, a) for w in done for y, f in done[w]
                for a, b in f if (y, b) in reachable}
        if more <= reachable:
            break
        reachable |= more
    bad = {w for w in done for y, f in done[w]
           if any((y, b) in reachable and b not in dict(f).values() for b in range(len(y)))}
    # Look for a path of length H to a relevant edge, allowing any start.
    # This is equivalent to an arbitrarily long prefix here by repeating a cycle.
    for _ in done:
        bad = {w for w in done if any(y in bad for y, f in done[w])}
    return [len(done), sum(map(len, done.values())), not bad]


def sample(x, mode, first, second, answer):
    u, R = maps(x, first)
    y, full = maps(x, second)
    need(y == block(u, mode), "join")
    S = {i: full[((0, 1) if mode else (1,))+i] for i in nodes(u)}
    relation = m["recurrence"](x, S, R)
    rank = {}
    for i, a in R.items():
        m["insert"](rank, {p: a.count(p) for p in a})
    d = len(nodes(x))
    initial = layers(x, mode, d+1)[d][0]
    K = len(initial)
    end = d*K
    need(end < 1600, "layer cap")
    source = layers(x, mode, end+4)
    target = layers(u, mode, end+3)
    for j, (v, _, _) in enumerate(target):
        for table, k in ((R, j), (S, j+1)):
            need(tuple(m["expand"](table, v)) == source[k][0], "visit word")
    good = bool(bit(source, mode, end))
    need(good == answer, "local result")
    if answer:
        need(all(a[0] == source[end][0] for a in source[end:]), "word onset")
    info = dict(nodes=d, K=K, layer=end, checked=len(target),
                defect=len(R)-len(rank), row=relation is not None, observed=good)
    if relation is not None:
        info["graph"] = graph(R, S, initial)
        n, _, certified = info["graph"]
        if certified:
            need(bool(bit(layers(x, mode, d+n+4), mode, d+n)) == answer, "graph onset")
    return info, R, S, target[0][0]


def proof_tests():
    records = []
    for mode in (False, True):
        d = half(mode)
        for x, path in ((app(d, d), []), (app(I, app(d, d)), [()]),
                        (app(d, (app(lift(d, 1), 0),)), [(1, 0)])):
            data = sample(x, mode, path, path+[()], True)[0]
            need(data["defect"] == 0, "full rank positive")
            records.append(data)
        v = lam(2, block(app(1, 1, 0), mode, 2))
        neg = sample(app(v, v, O), mode, [], [(0,), ()], False)[0]
        need(neg["defect"] == 0, "full rank negative")
        records.append(neg)
    # Two right paths with both indistinguishable variable columns active.
    p = (app((app(0, app(0, 1)),), I),)
    t = (app((app(I, 0),), app(I, 0)),)
    for update in (p, t):
        c = lam(2, app(0, app(2, app(1, 1, update))))
        x = app(c, c, p)
        second = []
        a = x
        while a[0] != 0:
            pos = first_head(a)
            a = one(a, pos)
            second.append(pos)
        if update == p:
            first = [i for i, v in walk(x) if v == p[0]]
            second.extend((1,)+i for i in first)
        else:
            first = [(1, 0)]
            second.append((1, 1, 0, 0, 0))
        info, R, S, visits = sample(x, False, first, second, False)
        j, k = (1, 0, 0, 0), (1, 0, 1, 0, 0)
        need(R[j] == R[k] and j in visits and k in visits, "active ambiguity")
        need(info["defect"] > 0, "rank defect")
        need(info["row"] == (update == p), "row condition")
        if update == p:
            n, choices, success = info["graph"]
            need(success and choices == 4 and n == 1, "ambiguous success")
        else:
            need([len(S[j]), len(S[k])] == [3, 1], "length discrepancy")
        records.append(info)
    return records


def graph_controls():
    # Abstract word substitutions. Emit a new first offset, relay it,
    # and end in a fixed offset. A loop before emission defeats the bound.
    R = [(0, 1), (2,), (3,), (4,), (5,)]
    S = [(2, 3), (4,), (5,), (4,), (5,)]
    out = []
    for j in range(2):
        rows = {i: v for i, v in enumerate(R)}
        cols = {i: v for i, v in enumerate(S)}
        out.append(graph(rows, cols, (0, 1)))
        R.extend([(0,), (1,)])
        S.extend([(0,), (1,)])
    need(out == [[3, 3, True], [3, 4, False]], "cycle sensitivity")
    return out


def specialize():
    # Compare the two exact presentation indices, including specialization
    # through the initial beta step of a program receiving its operator.
    total = 0
    L = lam(2, app(0, 1))
    d = half(False)
    for h in range(14):
        for t in (app(d, d), app(d, half(False, lift(d, 1))),
                  app((app(lift(d, 1), 0),), d)):
            for _ in range(h):
                t = block(t, False)
            a = layers(app((t,), 0), False, h+9)
            b = layers(app((t,), L), True, h+9)
            for j in range(h+6):
                need(bool(bit(a, False, j)) == bool(bit(b, True, j)), "specialization")
                total += 1
    return total


def tests():
    return dict(local=local(), proofs=proof_tests(), abstract_graphs=graph_controls(),
                specialization=specialize())


if __name__ == "__main__":
    result = tests()
    need(result == json.loads((root/"results/bare-decision/trace.json").read_text()), "stale output")
    print("PASS", result)
