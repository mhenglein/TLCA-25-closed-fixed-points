"""Query and cost controls. Uses finite raw closures without sharing."""
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import runpy


root = Path(__file__).resolve().parents[2]
lab = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, omega, one, need = (
    lab[k] for k in ("app", "lam", "I", "K", "omega", "one", "need"))
lift = lab["old"]["lift"]


@dataclass(frozen=True)
class Mark:
    color: str
    address: int
    term: tuple


@dataclass(frozen=True)
class Found:
    head: object
    stack: list
    visits: int
    queries: list
    completed: list
    ids: int


def start(t):
    return t, ()


def run(state, record=False, budget=2500000):
    """Stop also at literal Ω. Its entire stack stays pending."""
    stack, queries, completed = [], [], []
    ids = 0
    for time in range(budget):
        t, env = state
        if isinstance(t, Mark):
            queries.append((t.color, t.address, len(stack)))
            t = t.term
        if isinstance(t, str) or t == omega:
            return Found(t, stack, time+1, queries, completed, ids)
        if isinstance(t, int):
            state = env[t]
        elif len(t) == 2:
            stack.append(((t[1], env), time))
            state = t[0], env
        elif not stack:
            return Found((t[0], env), [], time+1, queries, completed, ids)
        else:
            arg, when = stack.pop()
            if record:
                completed.append((arg, time+1-when))
            ids += int(t == I)
            state = t[0], (arg,)+env
    raise AssertionError("UNKNOWN at visit cap")


def body(display, extra=False):
    t, env = display.head
    # Re-enter with a rigid variable. Subtract the sentinel visit.
    state = t, (start("k"),)+env
    if extra:
        middle = run(state)
        t, env = middle.head
        state = t, (start("unused"),)+env
    out = run(state)
    need(out.head == "k" and len(out.stack) == 1, "expected unary head")
    return out.stack[0][0], out.visits-1+(middle.visits if extra else 0)


def B(t):
    return lam(2, app(1, lift(t, 2)))


def power(f, k, x):
    for _ in range(k):
        x = f(x)
    return x


def axes():
    # All entries are closed or literal probes with no de Bruijn indices free.
    s = app(omega, I)
    L = lam(1, I)
    results = []
    for r in range(1, 7):
        def shells(t):
            return power(lambda a: (app(0, a),), r, t)

        def reader(t):
            return app(t, *([I]*(r-1)), L)

        def nest(*ts):
            z = s
            for t in reversed(ts):
                z = app(reader(t), z)
            return shells(z)

        def clone(col):
            u = s
            for j in reversed(range(r)):
                u = Mark(col, j, (app(0, u),))
            return u

        u = shells(s)
        g = lambda t: nest(t, t)
        m = lambda x, y: nest(x, y, x, y)
        for t in (m("z", u), m(u, "z")):
            out = run(start(app(t, *([I]*r))))
            need(out.head == "z" and len(out.stack) == r+1, "axis arity")
        first = run(start(app(g("z"), *([I]*r))))
        second = run(start(app(g(g("z")), *([I]*r))))
        need(first.head == "z" and second.head == omega and len(second.stack) == 1,
             "cutoff")
        totals = []
        for t in (g(clone("z")), m(clone("x"), clone("y"))):
            state = start(t)
            for _ in range(r):
                outer = run(state)
                need(not outer.queries, "early query")
                state, _ = body(outer)
            # Choose an operand of an exterior, permanent push first.
            wrapped = run(start(app(omega, t)))
            entered = wrapped.stack[0][0]
            need(wrapped.head == omega, "permanence")
            out = run(state)
            applied = run((app(0, *([I]*r)), (entered,)))
            for h in (out, applied):
                need(h.head == omega and len(h.stack) == 1, "hidden tail")
                need(run(h.stack[0][0]).head[0] == 0, "permanent argument")
            need(out.queries == applied.queries, "wrong query record")
            totals.append(out.queries)
        for c in ("x", "y"):
            visible = [(i, h) for a, i, h in totals[1] if a == c]
            need(visible == [(i, h) for a, i, h in totals[0]], "different words")
            need(visible == [(i, 2+r-1-i) for i in range(r)]*2, "wrong heights")
        results.append([r, len(totals[0]), len(totals[1])])
    return results


# λd w x.w I (x (λv.B(d d (λg.w (w g)) v)) I)
W = lam(2, app(1, app(1, 0)))
update = (app(3, app(3, 0)),)
receiver = (B(app(3, 3, update, 0)),)
V = lam(3, app(1, I, app(0, receiver, I)))
F = (B(app(V, V, W, 0)),)
D = lam(2, app(F, app(1, 1, 0)))


def slow(tag, last, inspect):
    p = app(omega, tag)
    x = app(D, D, p)
    need(one(one(x, (0,)), ()) == app(F, x), "fixed")
    y = app(F, x)
    a, b = start(x), start(y)
    measured, operands = [], Counter()
    m, e, total = 2, 12, 0
    for j in range(last+1):
        before = run(a, record=(j <= inspect))
        after = run(b)
        a, a_body = body(before, True)
        b, b_body = body(after, True)
        need(a_body == b_body == 3, "body")
        if j:
            # One complete input query, including its three-visit body.
            expected = j+13+e+measured[-1][1]+3
            total += m
            e, m = 3+(m+1)*e+m*m-m, m*m
        else:
            expected = 3
        need(after.visits == expected, "cost recurrence")
        need(before.ids == after.ids == total, "identity count")
        need(before.visits == expected+(1 if j else 4), "alias chain")
        measured.append([j, before.visits, after.visits, before.ids])
        if j > inspect:
            continue
        tags = []
        for arg, span in before.completed:
            out = run(arg)
            if out.head == omega:
                need(len(out.stack) == 1, "other zero")
                value, _ = out.stack[0][0]
                need(value == tag, "tag content")
                operands["tag"] += 1
                tags.append(span)
            else:
                need(isinstance(out.head, tuple), "ill-formed operand")
                operands["binder"] += 1
        need(tags == [j+4], "exactly one tag per layer")
    return [measured, dict(operands)]


def cuts():
    records = []
    for n in range(1, 6):
        # Read n layers and stop when the next query reaches the terminal.
        state = start(power(lambda t: app(F, t), n, "z"))
        for _ in range(n):
            out = run(state)
            need(isinstance(out.head, tuple), "missing layer")
            state, _ = body(out, True)
        out = run(state)
        need(out.head == "z" and len(out.stack) == 2*n, "cutoff")
        records.append([n, out.visits, out.ids])
    return records


def tests():
    return dict(axes=axes(), slow=slow(I, 5, 4), second=slow(K, 4, 4),
                cuts=cuts())


if __name__ == "__main__":
    expected = json.loads((root/"results/paired-inputs/trace.json").read_text())
    need(tests() == expected, "output changed")
    print("PASS")
