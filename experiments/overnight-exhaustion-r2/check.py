"""#152. Small controls for notes/overnight-exhaustion-r2.md. Python 3.12."""
from itertools import combinations, permutations, product
from pathlib import Path
import platform
from runpy import run_path

lib = run_path(str(Path(__file__).resolve().parents[1] / "fixed-descent/control.py"))
app, lam, run, steps, check = (lib[k] for k in ("app", "lam", "run", "steps", "check"))
I, K, omega = lib["I"], lib["K"], lib["omega"]
calls = 0


def fire(term, path):
    global calls
    # E001 checks the same contraction by substitution with fresh names.
    out = run(term, path)
    calls += 1
    return out


def reaches(term, goal):
    """Follow just a requested path. No negative inference on a miss."""
    for _ in range(64):
        if term == goal:
            return
        op, path = term, ()
        while isinstance(op, tuple) and len(op) == 2:
            if isinstance(op[0], tuple) and len(op[0]) == 1:
                break
            op, path = op[0], path + (0,)
        else:
            break
        term = fire(term, path)
    raise RuntimeError("UNKNOWN: requested weak head path not verified")


def t_call(g, x):
    c = lam(2, app(g, app(1, 1, 0)))
    return app(c, c, x)


def r_call(g, tag):
    d = lam(2, t_call(g, app(1, 1, 0)))
    return app(d, d, tag)


def rule(i):
    # lambda g0 g1 g2 x0 x1 x2. T_gi(x_(i+1)). The g index is under two binders.
    c = lam(2, app(7 - i, app(1, 1, 0)))
    return lam(6, app(c, c, 2 - (i + 1) % 3))


def column_controls():
    # A single table argument implementing all nine assignments. This models
    # the added equation, not the construction of the waiting term itself.
    second = lam(2, 0)
    values = [omega, I, K, app(I, K), app(omega, I), app(K, I),
              r_call(I, K), r_call(omega, I), t_call(omega, K)]
    table = I
    for x in reversed(values):
        table = lam(1, app(0, x, table))
    assignment = lam(1, app(0, table))
    slot = 0
    for x in values:
        reaches(app(assignment, lam(1, app(slot, K))), x)
        slot = app(slot, second)


def beta_controls():
    # T accepts any input. The two tags are visibly different normal forms.
    check(I != K and not list(steps(I)) and not list(steps(K)))
    for g in (I, K, omega, app(K, I)):
        for x in (I, K, omega, app(omega, K)):
            t = t_call(g, x)
            reaches(t, app(g, t))
            r = r_call(g, x)
            reaches(r, t_call(g, r))
            reaches(r, app(g, t_call(g, r)))
            # Join R with g R by unfolding R in the argument as well.
            other = fire(fire(app(g, r), (1, 0)), (1,))
            check(other == app(g, t_call(g, r)))
    a, b = r_call(omega, I), r_call(omega, K)
    trace = [(b, a, a), (a, a, b), (a, b, a)]
    for state, nxt in zip(trace, trace[1:] + trace[:1]):
        for i, x in enumerate(nxt):
            joint = t_call(omega, x)
            reaches(app(rule(i), omega, omega, omega, *state), joint)
            reaches(x, joint)
    # The same first local input but different first outputs.
    check(trace[1][0] == trace[2][0] and trace[2][0] != trace[0][0])

    # A bare rotation passes at I,I but fails at K I,I even on valid inputs.
    const = app(K, I)
    reaches(app(const, I), I)
    reaches(app(I, K), K)
    reaches(app(const, K), I)
    # The corrected T rule works on that same source.
    u = t_call(const, K)
    reaches(u, I)
    reaches(app(const, u), I)
    reaches(app(rule(0), const, I, I, I, K, omega), u)


def stage_controls():
    # The literal head block of Stages.lean. Only the shape of the auxiliary
    # term g matters, since its value is never inspected by this block.
    d = lam(2, app(0, app(1, 1, 0)))
    g, e, succ, index = K, I, I, omega
    nxt = app(succ, index)
    for u in (I, app(K, I), omega):
        # lambda f g x w r. f x (u (e x)) (f (succ x) w (g (succ x)) r)
        aux = lam(5, app(4, 2, app(u, app(e, 2)),
                         app(4, app(succ, 2), 1, app(3, app(succ, 2)), 0)))
        f = app(d, d, lam(1, app(aux, 0, g)))
        for payload in (app(u, 0), app(u, omega)):
            tail = app(g, index)
            initial = app(f, index, payload, tail)
            item = app(f, nxt, payload, app(g, nxt))
            after = app(f, index, app(u, app(e, index)), app(item, tail))
            reaches(initial, after)
            # The old whole payload is still the selected item's operand.
            check(after[1][0][0][1] == payload)
    # Cost-order control. Absorbing round two into round one charges two
    # copies of the old argument contraction, despite a single root step.
    delta = lam(1, app(0, 0))
    start = app(delta, app(I, I))
    inside_then_head = fire(fire(start, (1,)), ())
    head_then_copies = fire(fire(fire(start, ()), (0,)), (1,))
    check(inside_then_head == head_then_copies == app(I, I))
    old, new = (1, 1), (1 + 2 * 1, 0)
    check(sum(old) < sum(new) and new[::-1] < old[::-1])
    # The fresh-name step preserves an erasure, not equality of arbitrary
    # shared terms. Both names must be absent at the endpoint.
    for x, y in ((0, 0), (0, 1)):
        reaches(app(lam(2, I), x, y), I)


def table_controls():
    # Abstract transitions on two symbols. They need not be lambda realizable.
    states = list(product(range(2), repeat=2))
    counts = [0, 0, 0, 0]
    for outputs in product(states, repeat=len(states)):
        step = dict(zip(states, outputs))
        arrow = any(x == 0 and y == 1 for u in states for x, y in zip(u, step[u]))
        branch = any(u[i] == v[i] and step[u][i] != step[v][i]
                     for i in range(2) for u, v in combinations(states, 2))
        counts[2 * arrow + branch] += 1
        for u in states:
            v, w = step[u], step[step[u]]
            if not arrow:
                check(step[w] == w)
            if not branch:
                check(step[w] == v)
            if step[step[w]] != w:
                check(arrow and branch)

    # Only short distinct-state cycles. Start with one fixed representative
    # of each rotation and compare all local histories for a conflict.
    cases = 0
    for n in (2, 3):
        for m in (3, 4):
            for chosen in combinations(list(product(range(2), repeat=n)), m):
                for tail in permutations(chosen[1:]):
                    seq = (chosen[0],) + tail
                    trans = list(zip(seq, seq[1:] + seq[:1]))
                    check(any(any(x == 0 and y == 1 for x, y in zip(u, v))
                              for u, v in trans))
                    check(any(u[i] == v[i] and a[i] != b[i]
                              for i in range(n) for (u, a), (v, b) in combinations(trans, 2)))
                    cases += 1
    # Each segment can be forced to collide separately if there are only two
    # output classes. The six assigned cells must have no shared address.
    assignments = 0
    for rows in product(list(product(range(2), repeat=3)), repeat=3):
        used = []
        for s, row in enumerate(rows):
            i, j = next((i, j) for i, j in combinations(range(3), 2) if row[i] == row[j])
            used.extend(((s, i), (s, j)))
        check(len(set(used)) == 6)
        assignments += 1
    return counts, cases, assignments


if __name__ == "__main__":
    beta_controls()
    column_controls()
    stage_controls()
    print("Python", platform.python_version(), "replayed contractions", calls)
    print("2-bit maps by arrow/branch (00,01,10,11), cycles, assignments", table_controls())
