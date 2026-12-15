"""Check triangular identity pushes, time, and the two cut estimates."""
from itertools import islice
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
old = runpy.run_path(str(root / "experiments/divergent-cost/trace.py"))
app, lam, I, need, machine, intervals, trees, shape = (
    old[k] for k in ("app", "lam", "I", "need", "machine",
                     "interval_table", "trees", "shape"))


def loop(m, builder):
    slow = 0
    for _ in range(m):
        slow = app(1, slow)
    driver = lam(4, app(2, 0, app(3, 3, (app(3, app(2, 0)),),
                                   (app(2, app(0, I)),), (slow,))))
    return app(driver, driver, builder, builder, I)


def groups(term, howmany, cap):
    blocks = []
    for e in islice(machine(term), cap):
        if e[:2] == ("+", 0):
            if len(blocks) == howmany:
                return blocks
            blocks.append([])
        blocks[-1].append(e)
    raise AssertionError("UNKNOWN at the machine cap")


def loops():
    B = (app(0, I),)
    # In the failed variant s at stage one is the continuation.
    bad = groups(loop(2, I), 6, 1000)
    need(len(bad[4]) != 10, "initial trial did not expose early pops")
    checks = visits = deep = 0
    sample = []
    for m, stages in ((2, 14), (3, 10), (4, 8), (5, 7)):
        trace = groups(loop(m, B), stages * 2, 300000)
        s = 3
        for n in range(stages):
            setup, body = trace[2*n:2*n+2]
            need(len(setup) == 8+n and intervals(setup)[0][1] == 4, "driver")
            q = 1 + n*(n+1)//2
            need(len(body) == s + 8 + 4*n + 7*(q-1), "stage time")
            table = intervals(body)
            need(table[0][1] == q+1, "stage peak")
            tall = sorted((h, t) for i, (_, h, t) in table.items() if h >= 2)
            need([h for h, _ in tall] == list(range(2, q+2)), "height spectrum")
            need(all(s <= t <= len(body) for _, t in tall), "slow intervals")
            visits += len(setup) + len(body)
            deep += q
            checks += 1
            s = 3 + m*(1+s)
        sample.append([m, stages-1, len(body), table[0][1]])
    return dict(stages=checks, tall_intervals=deep, driver_and_body_visits=visits,
                final_stage_m_n_body_peak=sample,
                bad_first_six_block_lengths=list(map(len, bad)))


def gated(tree):
    # [F y] with F = I, free y replaced by the next call.
    head = app(0, (app(1, 0),))
    call = app(0, app(1, 1, tree))
    d = lam(2, app(0, app(head, call)))
    return app(d, d, I)


def gate_checks():
    histories = integrals = visits = 0
    for m in range(2, 6):
        for tree in trees(m):
            _, r = shape(tree)
            # Stop after the variable of I in each generation. The ordinary
            # run of I y visits the application, binder, variable at 0,1,0.
            run = []
            j = 0
            for e in islice(machine(gated(tree)), 50000):
                run.append(e[1])
                path = (0, int(j > 0), 0, 0, 1, 0, 1, 0, 1)
                if e[2] != path:
                    continue
                need(e[:2] == ("v", 0), "static variable")
                need(max(run) == 2+r*j, "height bonus")
                histories += 1
                for a in (1, 2, 3):
                    for center in (0, 2, 5, 13):
                        weights = [a**(-abs(k-center)) for k in range(max(run)+1)]
                        measured = sum(weights[h] for h in run)
                        base = weights[0] * 2 + weights[1]
                        lo = base * sum((m/a**r)**i for i in range(j+1))
                        hi = base * sum((m*a**r)**i for i in range(j+1))
                        need(lo / a <= measured <= (40*a*a) * hi, "weighted visits")
                        integrals += 1
                j += 1
                if j == 5:
                    break
            need(j == 5, "UNKNOWN at the gate cap")
            visits += len(run)
    return dict(histories=histories, weighted_prefixes=integrals, gate_visits=visits)


def projection():
    # Check that linear rescaling never attaches an inside deletion to an
    # exterior visit. The new trace comes from actual capture-free reduction.
    tests = groups_seen = outside = 0
    examples = [t for n in range(2, 10) for t in old["terms"](n, 0)]
    for term in (loop(2, (app(0, I),)), gated((0, 0))):
        examples.extend([term, app(I, term), app(term, I)])
    for t in examples:
        for p, r in old["walk"](t):
            if not old["redex"](r):
                continue
            tests += 1
            omit = {p, p+(0,)}
            for rel, v in old["walk"](r[0][0]):
                if isinstance(v, int):
                    d, node = 0, r[0][0]
                    for edge in rel:
                        d += len(node) == 1
                        node = node[edge]
                    if d == v:
                        omit.add(p+(0, 0)+rel)
            new = machine(old["one"](t, p))
            chunk = []
            for op, height, path in islice(machine(t), 500):
                chunk.append((height, path[:len(p)] == p))
                if path in omit:
                    need(op != "end", "lost a display")
                    continue
                kind, h, q = next(new)
                need((op, height) == (kind, h), "action")
                need(len(chunk) <= 4 and all(abs(k-h) <= 1 for k, _ in chunk),
                     "stretch or height bound")
                if path[:len(p)] != p:
                    need(len(chunk) == 1 and path == q, "exterior visit")
                    outside += 1
                else:
                    need(all(inside for _, inside in chunk), "mixed regions")
                groups_seen += 1
                chunk.clear()
                if op == "end":
                    need(next(new, None) is None, "extra visits")
    return dict(contractions=tests, exterior_visits=outside, rescaled_groups=groups_seen)


def tests():
    return {**loops(), **gate_checks(), **projection()}


if __name__ == "__main__":
    result = tests()
    print(json.dumps(result, sort_keys=True))
    need(result == json.loads((root / "results/recurring-visits/trace.json").read_text()),
         "stored result differs")
