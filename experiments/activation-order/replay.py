"""Replay the register against labelled beta residuals, both individual
contractions and grouping each return as one parallel development.

Keep the two thread sites, old argument and unused first-field copy in
passive pair contexts. This does not emulate the negative trial predicate,
the self-referential printer or equality of the intended targets.
"""
from itertools import count
import json
from pathlib import Path
import runpy
import sys

pr = runpy.run_path(str(Path(__file__).resolve().parents[1] / "key-projection/trace.py"))
(at, plain, label, walk, app, lam, need, redex, I, K, omega, row,
 first, second, head, append, below, over, replay) = (pr[k] for k in
    "at plain label walk app lam need redex I K omega row first second "
    "head append below over replay".split())
one = pr["old"]["lab"]["one"]
L = lam(2, 0)
term = app(I, I)
fin = app(omega, K)
sites = (second + first, second * 2 + first)
child = second * 3
reg = (0, 1)
Y = lam(3, row(app(omega, app(2, 2, 1, 0)),
               row(app(1, K), row(app(1, K), app(2, 2, app(1, L), 0)))))


def linked(xs, end):
    for x in reversed(xs):
        end = row(x, end)
    return end


def mask(t, cut, addr=(), depth=0):
    if addr in cut:
        need(t == term, "mask must stand for I I")
        return depth
    if isinstance(t, int):
        need(t < depth, "input must be closed")
        return t
    return tuple(mask(v, cut, addr + (i,), depth + (len(t) == 1))
                 for i, v in enumerate(t))


def inside(cut):
    return sorted(cut, key=lambda v: (len(v), v), reverse=True)


def develop_plain(t, cut):
    for p in inside(cut):
        t = one(t, p)
    return t


def check(path, plan, shared, serial):
    n = len(plan)
    need(len(path) == n + 1 and n > 0, "number of rows")
    for i, cut in enumerate(plan):
        need(develop_plain(path[i], cut) == path[i+1], "wrong path")
    end = lam(1, row(path[n], app(0, 0)))
    w = app(end, end)
    r = linked(path[:-1], w)
    if shared:
        slots = [mask(m, cut) for m, cut in zip(path, plan)]
        src = app(lam(1, linked(slots, w)), term)
        need(one(src, ()) == r, "restoring original entries")
        moves = [reg + (1,), reg]
    else:
        src = r
        moves = [reg + second * i + first + p for i, cut in enumerate(plan)
                 for p in inside(cut)]
    b = [{m} for m in moves] if serial else [set(moves)]
    x = label(app(Y, Y, src, fin), count())
    split, t = [], x
    for _ in range(3):
        t = append(t, split, head(t))
    for addr in (*sites, child + reg):
        for _ in range(3 + shared):
            t = append(t, split, head(t, addr))
    t = append(t, split, child + reg + second * (n-1))
    need(len(split) == 13 + 3 * shared, "unexpected controller size")
    u = plain(replay(x, b))
    need(plain(at(t, child)) == u, "split does not reach the child")
    need(u == app(Y, Y, linked(path[1:], w), fin), "wrong first shift")

    e = []
    for i in range(n + 2):
        projected = over(x, e, split)
        result = replay(t, projected)
        expected = linked([path[min(n, i+j+1)] for j in range(n)], w)
        need(plain(at(result, child)) == app(Y, Y, expected, fin), "shift")
        for addr in sites:
            need(plain(at(result, addr)) == path[min(i, n)], "site")
            for h in range(i):
                block = projected[h*len(b):(h+1)*len(b)]
                positions = [p for rnd in block for p in below(addr, rnd)]
                cut = plan[h] if h < n else set()
                need(len(positions) == len(cut) and set(positions) == cut,
                     "wrong surviving steps")
                if serial and not shared:
                    need(positions == inside(cut), "inner-first order")
        e = b + [below(child, rnd) for rnd in projected]
    return [n, len(split), len(moves)]

def programmed(choices):
    # Each entry starts as a spine with one more I operand than its index.
    # C is closed normal. Its post-release behavior is immaterial.
    code = lam(2, app(0, 1, I))
    keys, runs = list(choices), []
    total = max(max(v) for v in choices.values())
    for k in keys:
        need(len(set(choices[k])) == len(choices[k]) == k+1, "timing")
        numeral = lam(1, app(0, *([I] * (k+1))))
        raw = app(numeral, I, code, numeral, K)
        calls = [p for p, v in walk(raw) if redex(v)]
        need(calls == [(0, 0, 0)], "only numeral redex")
        runs.append(one(raw, calls[0]))
    path = [linked(runs, omega)]
    plan = []
    for j in range(1, total+1):
        cut = set()
        for i, k in enumerate(keys):
            if j in choices[k]:
                (p, r), = [(p, v) for p, v in walk(runs[i]) if redex(v)]
                need(r == term, "guard")
                cut.add(second * i + first + p)
                runs[i] = one(runs[i], p)
        path.append(linked(runs, omega))
        plan.append(cut)
    for k, u in zip(keys, runs):
        need(u == app(I, code, lam(1, app(0, *([I]*(k+1)))), K), "finished")
    return path, plan


def general():
    # Copying across a binder, nested old redexes, idle time and erasure.
    wrapper = lam(1, row(0, 0))
    initial = app(wrapper, app(I, lam(1, app(I, 0))))
    x = row(initial, app(K, omega, term))
    plan = [{first, first + (1,)}, set(), {second + (0,)}, {second}]
    path = [x]
    for rnd in plan:
        path.append(develop_plain(path[-1], rnd))
    need(path[-1] == row(row((app(I, 0),), (app(I, 0),)), omega), "copy")
    return path, plan


def tests():
    result = []
    for path, plan, shared in [
        (*general(), False),
        (*programmed({0: [1]}), True),
        (*programmed({0: [3], 2: [1, 3, 4]}), True),
        (*programmed({3: [1, 2, 4, 5]}), True)
    ]:
        for serial in (False, True):
            result.append(check(path, plan, shared, serial))
    print(json.dumps({"rounds_a_b": result, **pr["stats"]}, sort_keys=True))


def lean():
    prior = Path(__file__).resolve().parents[2] / "reviews/replication-rate.md"
    prefix = prior.read_text().split("```lean\n", 1)[1].split("theorem transfer ", 1)[0]
    print(prefix + """theorem addFull (i j : Nat) (x : T A) :
    full j (full i x) = full (i+j) x := by
  induction i generalizing x with
  | zero => simp [full]
  | succ i h =>
    rw [Nat.succ_add]
    exact h (dev x)

theorem allTargets (s : T A) (i j : Nat) (t : T A) :
    Compare j (full i s) t ↔ Compare (i+j) s t := by
  rw [exactCost, exactCost, addFull]

theorem minimum (s t : T A) (i k : Nat)
    (h : ∀ n, Compare n s t ↔ k ≤ n) (j : Nat) :
    Compare j (full i s) t ↔ k-i ≤ j := by
  rw [allTargets, h]
  omega
#print axioms allTargets
#print axioms minimum
end FrontierResearch.ReplicationTest""")

if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        lean()
    elif not sys.argv[1:]:
        tests()
    else:
        raise SystemExit("usage: replay.py [--stdin]")
