"""Two binary stacks. Check every β step with indices and with fresh names."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
tool = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, J, O, check, one, code, redex, walk, replay = (
    tool[k] for k in ("app", "lam", "I", "K", "J", "omega", "need",
                      "one", "code", "redex", "walk", "replay"))
u = lam(2, app(O, app(1, 1, 0)))
answers = app(u, u, I), app(u, u, K)
empty = lam(4, app(0, 3))


def push(bit, tail):
    return lam(4, app(0, 2 - bit, tail + 4 if isinstance(tail, int) else tail))


def stack(s):
    t = empty
    for b in reversed(s):
        t = push(int(b), t)
    return t


def compile_table(program):
    """At ≥ 3 states no state selector can equal the last operand K."""
    n = len(program)
    check(n >= 3, "too few states")

    def state(i):
        check(0 <= i < n, "missing state")
        return lam(n, n - 1 - i)

    def ins(op, k, *targets):
        if op == "halt":
            return lam(4, app(0, lam(1, app(0, code(answers[k]), I, J))))
        a = [3, 2]  # stack variables of λs t d j
        if op == "push":
            b, q = targets
            a[k] = push(b, a[k])
            return lam(4, app(0, 1, 1, *a, state(q)))
        check(op == "pop" and len(targets) == 3, "bad command")
        branches = []
        for kind, q in enumerate(targets):
            args = a.copy()
            if kind:
                args[k] = 4
            branches.append(lam(4 + int(kind > 0), app(0, 1, 1, *args, state(q))))
        return lam(4, app(0, a[k], *branches, I, *a, 1, I))

    d = lam(4, app(0, *(ins(*row) for row in program), 2, 1, 3, I))
    return lambda q, s, t: app(d, d, stack(s), stack(t), state(q), K)


def transition(p, q, s, t):
    """Reference action on ordinary strings with the top at the left."""
    op, k, *targets = p[q]
    st = [s, t]
    if op == "push":
        b, q = targets
        st[k] = str(b) + st[k]
    else:
        check(op == "pop", "unexpected halt")
        q = targets[1 + int(st[k][0]) if st[k] else 0]
        st[k] = st[k][1:]
    return q, *st


def phase(t):
    """Test *all* positions. The designated redex must be on the spine."""
    paths = [p for p, v in walk(t) if redex(v)]
    check(len(paths) == 1 and not any(paths[0]), "redex count or location")
    check(t[1] == K, "final K")
    v = t[0]
    while isinstance(v, tuple) and len(v) == 2:
        check(v[1] != K, "earlier K")
        v = v[0]
    return one(t, paths[0])


def trial(program, s, t, limit, answer):
    literal = compile_table(program)
    cfg = (0, s, t)
    x = literal(*cfg)
    steps = 0
    for i in range(limit + 1):
        check(x == literal(*cfg), "wrong successor")
        op, k, *_ = program[cfg[0]]
        if op == "halt":
            check(k == answer, "wrong result")
            break
        if i == limit:
            check(answer is None, "did not halt in fixture")
            return [i, steps]
        extra = int(op == "pop" and bool(cfg[1 + k]))
        cfg = transition(program, *cfg)
        cost = 4 + len(program) + 4 + 1 + (4 + 1 + 4 + extra + 1 if op == "pop" else 0)
        for _ in range(cost):
            x = phase(x)
        steps += cost
    else:
        raise AssertionError("fixture")
    for _ in range(4 + len(program) + 4 + 1 + 1):
        x = phase(x)
        steps += 1
    check(x == app(K, code(answers[k]), I, J), "release form")
    for pos in [(0, 0), (0,), ()]:
        x = one(x, pos)
    x, extra = replay(x, answers[k])
    check(x == answers[k], "wrong decoded nonnormal term")
    check(one(one(x, (0,)), ()) == app(O, x), "not the stated unfolding")
    return [i, steps, 3 + extra, k]


def tests():
    # Move the first stack to the second, then test its top.
    p = (("pop", 0, 3, 1, 2), ("push", 1, 0, 0), ("push", 1, 1, 0),
         ("pop", 1, 4, 4, 5), ("halt", 0), ("halt", 1))
    cases = {s + "/" + t: trial(p, s, t, 2 * len(s) + 2, int((t[::-1] + s or "0")[-1]))
             for s in ["", "0", "1", "001", "10"] for t in ["", "10"]}
    loop = (("push", 0, 0, 1), ("pop", 0, 2, 0, 2), ("halt", 1))
    # A width-one test on only the spine misses the redex in the operand.
    sigma = lam(3, app(0, 2))
    d = lam(2, app(0, app(1, 1, 0), 0))
    w = app(d, d, sigma)
    r = one(one(w, (0,)), ())
    f = lam(1, app(sigma, 0, sigma))
    check(one(app(f, w), ()) == r, "false positive join")
    paths = [list(p) for p, term in walk(r) if redex(term)]
    check(paths == [[0], [0, 1, 0]], "missing internal redex")
    return {"halting": cases, "cycle": trial(loop, "1", "", 12, None),
            "redexes_at_false_positive": paths}


if __name__ == "__main__":
    result = tests()
    check(result == json.loads((root / "results/proof-bounds/trace.json").read_text()),
          "trace changed")
    print("PASS", result)
