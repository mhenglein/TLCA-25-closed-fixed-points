"""Test surviving operands, complete configurations and the alias counter."""
from itertools import islice
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
cost = runpy.run_path(str(root / "experiments/divergent-cost/trace.py"))
lab = cost["lab"]
app, lam, I, K, O, one, redex, walk, need = (
    cost[k] for k in ("app", "lam", "I", "K", "O", "one", "redex", "walk", "need"))
S, subst = lab["old"]["S"], lab["subst"]
D = lam(3, app(2, 2, 1, 0))
W = lam(3, app(0, app(1, S), app(1, K), app(1, I),
               app(2, 2, lam(1, app(3, 3, lam(1, app(3, app(1, 0)))))),
               app(2, 2, I), app(2, 2)))
A = lam(4, app(1, app(3, 3, app(2, I), 1, 0), app(0, 0)))
X = app(A, A, O, K, W)
# Cancellation works with any fixed R.
R = app(O, app(I, I))


def wrap(t, n):
    for _ in range(n):
        t = app(D, D, t, R)
    return t


def inline(t, env, path, mark, depth=0):
    # Every supplied closure is closed. Develop all copies of the one
    # marked redex, including those introduced by the environment.
    if isinstance(t, int):
        if t < depth:
            return t
        return inline(*env[t-depth], mark)
    parts = tuple(inline(c, env, path+(i,), mark, depth+(len(t) == 1))
                  for i, c in enumerate(t))
    if path == mark:
        need(redex(parts), "marked root stopped being a redex")
        return subst(parts[0][0], parts[1])
    return parts


def machine(t, mark=None):
    stack, env, path = [], (), ()
    while True:
        level = len(stack)
        if isinstance(t, int):
            yield ("v", level, path), None
            t, env, path = env[t]
        elif len(t) == 2:
            children = [(t[i], env, path+(i,)) for i in (0, 1)]
            yield ("+", level, path), tuple(
                inline(*c, mark) for c in children + stack[::-1])
            stack.append(children[1])
            t, env, path = children[0]
        elif not stack:
            yield ("end", 0, path), None
            break
        else:
            yield ("-", level, path), None
            env = (stack.pop(),) + env
            t, path = t[0], path+(0,)


def deleted(t, p):
    r = t
    for i in p:
        r = r[i]
    remove = {p, p+(0,)}

    def visit(a, q, d):
        if isinstance(a, int):
            if a == d:
                remove.add(q)
            return
        for i, child in enumerate(a):
            visit(child, q+(i,), d+(len(a) == 1))

    visit(r[0][0], p+(0, 0), 0)
    return remove


def compare(t, p, cap):
    left = list(islice(machine(t, p), cap))
    remove = deleted(t, p)
    keep = [i for i, (e, _) in enumerate(left) if e[2] not in remove]
    right = list(islice(machine(one(t, p)), len(keep)))
    need(len(right) == len(keep), "short run")
    checked = entries = 0
    for i, (e, spine) in zip(keep, right):
        orig, expected = left[i]
        need(e[:2] == orig[:2], "event mismatch")
        need(spine == expected, "inlined entries after developing residuals")
        if spine:
            need(len(spine) == e[1]+2, "arity")
            checked += 1
            entries += len(spine)
    source = cost["interval_table"]([e for e, _ in left])
    retained = set(keep)
    for i, (j, _, size) in source.items():
        need(i in retained or (j not in retained and size == 2), "lost long push")
    return checked, entries


def replay(t, cap):
    events, spines = zip(*islice(machine(t), cap))
    # Independently reduce the actual term at its head, with explicit
    # substitution checked a second time on fresh named variables.
    for event, spine in zip(events, spines):
        if event[0] == "+":
            need(app(*spine) == t, "assembled spine")
        if event[0] == "-":
            u, p = t, ()
            while not redex(u):
                need(isinstance(u, tuple) and len(u) == 2, "no head redex")
                u, p = u[0], p+(0,)
            t = one(t, p)
    return events, spines, cost["interval_table"](events)


def gate_controls():
    checked = 0
    for m in range(2, 5):
        for tree in cost["trees"](m):
            _, r = cost["shape"](tree)
            for payload in (K, O):
                d = lam(2, app(0, K, app(1, 1, tree), payload))
                events, spines, table = replay(app(d, d, I), 700)
                gates = [(spines[i], h, size) for i, (_, h, size) in sorted(table.items())
                         if events[i][1] == 0 and spines[i][1] == payload]
                need(len(gates) >= 4, "short gate run")
                a = 4
                for j, (_, h, size) in enumerate(gates[:4]):
                    need((h, size) == (3+r*j, a+4), "erasing gate")
                    checked += 1
                    a = m*a+1
    return checked


def tests():
    small = [t for n in range(2, 10) for t in cost["terms"](n, 0)]
    pair = K, lam(2, 0)
    wrappers = [wrap(t, j) for j in range(1, 5) for t in pair]
    programs = [X, app(O, app(W, W)), *wrappers]
    comparisons = checked = entries = 0
    for terms, cap in [(small, 40), (programs, 240)]:
        for t in terms:
            for pos, r in walk(t):
                if redex(r):
                    a, b = compare(t, pos, cap)
                    checked += a
                    entries += b
                    comparisons += 1
    base = None
    payloads = 0
    for t in wrappers:
        events, spines, table = replay(t, 480)
        if base is None:
            base = events
        need(events == base, "changed control")
        labels = [(spines[i], size) for i, (_, _, size) in sorted(table.items())
                  if events[i][1] == 1]
        need(len(labels) >= 20, "too few payloads")
        for j, (pieces, size) in enumerate(labels):
            need(pieces == ((D, D), t[0][1], R) and size == j+4, "dormant operand")
            payloads += 1
    events, spines, table = replay(X, 580)
    count, counter = 0, O
    for i, (_, _, length) in sorted(table.items()):
        if events[i][1] == 3:
            need(spines[i] == (A, A, counter, K, W), "wrong call")
            need(length == count+2, "alias length")
            counter, count = app(counter, I), count+1
    need(count >= 15, "too few setups")
    events, spines, table = replay(app(O, app(W, W)), 300)
    need(0 not in table, "outer frame popped")
    lengths = []
    for i, (_, _, size) in sorted(table.items()):
        need(spines[i][-1] == app(W, W), "lost U")
        lengths.append(size)
    need(lengths == list(range(2, len(lengths)+2)), "alias control")
    return dict(conversions=comparisons, retained_pushes=checked,
                compared_entries=entries, erasing_gates=gate_controls(), wrappers=len(wrappers), payloads=payloads,
                complete_counter_calls=count, last_omega_length=lengths[-1])


if __name__ == "__main__":
    out = root / "results/long-arguments/trace.json"
    result = tests()
    print(json.dumps(result, sort_keys=True))
    need(result == json.loads(out.read_text()), "stored result differs")
