"""Check raw guard steps, common-prefix copying and a finite wave schedule."""

from functools import cache
import json
from pathlib import Path
from runpy import run_path
import sys

beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs" / "trace.py"))
var, lam, app, get, at, run, pair, I, K, step = (
    beta[key] for key in "var lam app get at run pair I L step".split()
)
a, f, g, t, y, z = map(var, "a f g t y z".split())
# A normal decoder stub returning a literal pair, in place of the
# certificate check, self-description and interpreter.
C = lam("n discard", pair(K, var("n")))


def numeral(k):
    return lam("h", app(var("h"), *([I]*(k+1))))


def raw(n):
    return app(n, I, C, n, pair(n, I))


def children(q):
    if q.op == "var":
        return ()
    return (q.y,) if q.op == "lam" else (q.x, q.y)


@cache
def redexes(q):
    return int(q.op == "app" and q.x.op == "lam") + sum(map(redexes, children(q)))


@cache
def head_normalizes(q):
    if q.normal:
        return True
    if q.op == "lam":
        return head_normalizes(q.y)
    op = q
    while op.op == "app":
        op = op.x
    return op.op == "var" or head_normalizes(step(q))


@cache
def solvable_parts(q):
    return head_normalizes(q) and all(map(solvable_parts, children(q)))


def guard(k):
    n = numeral(k)
    q = raw(n)
    count = 0
    while q is not app(C, n, pair(n, I)):
        assert redexes(q) == 1 and solvable_parts(q)
        q = step(q)
        count += 1
    assert count == k+3 and step(step(q)) is pair(K, n)
    return count


def generators():
    nxt = lam("h", app(t, var("h"), I))
    stage = app(f, f, g, t)
    child = app(f, f, g, nxt)
    terminal = app(g, f, g, t)
    end = app(g, f, g, nxt)
    return (lam("f g t y z", app(stage, app(a, raw(t)), app(app(child, y, end), z))),
            lam("f g t", app(app(child, app(a, raw(t)), end), terminal)))


def advance_children(q, rounds):
    for _ in range(rounds):
        q = step(q)
    return q


def copies(k, j):
    # Down k first children, back at k, then down a fresh sibling to j.
    front, back = generators()
    assert front.normal and back.normal and 0 < k < j
    n = numeral(0)
    q = lam("a", app(front, front, back, n, app(a, pair(K, I)), app(back, front, back, n)))
    fields = []
    for level in range(j+1):
        p = "d" + "rl"*level
        if level:
            # Only the index of the selected stage and its terminal is needed.
            for suffix in ("llr", "rr"):
                q = at(q, p+suffix, lambda u: lam("h", step(u.y)))
        if level in (k, j):
            q = run(q, [(p+"r", 3)])
            field = p+"rllrr"
            assert get(q, field) is raw(numeral(level))
            q = run(q, [(field, 1)])
            if level == k:
                q = run(q, [(p, 5)])
                field = p+"rrllrr"
            fields.append((field, level))
        else:
            q = run(q, [(p, 5)])
    count = k+1
    W = app(I, *([I]*count))
    paths = [path+"l"*(3+level+1-count) for path, level in fields]
    pattern = q
    for path in paths:
        assert get(q, path) is W
        pattern = at(pattern, path, lambda _: var("shared"))
    call = app(lam("shared", pattern), W)
    assert not call.free and step(call) is q
    for r in range(count+1):
        first = step(advance_children_in_operand(call, r))
        second = run(q, [(path, r) for path in paths])
        assert first is second
    return count


def advance_children_in_operand(q, count):
    return app(q.x, advance_children(q.y, count))


def waves(addresses, steps):
    # Keep earliest occurrences only. Carry the action word and clock.
    labels = {(): 0}
    levels = [((), 0)]
    pending = []
    for clock in range(1, steps+1):
        work, levels = levels, []
        guards, pending = pending, []
        for word, k in work:
            if k in addresses:
                pending.append((word+(k,), raw(numeral(k))))
            if k < max(addresses):
                levels.append((word, k+1))
        for child, term in guards:
            term = step(term)
            if term.x.x is C:
                labels[child] = clock
                levels.append((child, 0))
            else:
                pending.append((child, term))
    for word, age in labels.items():
        assert age == sum(2*k+4 for k in word)
    return len(labels), max(map(len, labels))


def controls():
    rounds = [guard(k) for k in range(32)]
    cases = [copies(i, j) for j in range(2, 10) for i in range(1, j)]
    n, depth = waves([0, 2, 3], 52)
    return {"guard_cases": len(rounds), "serial_steps": sum(rounds),
            "copy_cases": len(cases), "copy_prefixes": sum(c+1 for c in cases),
            "wave_words": n, "max_depth": depth}


LEAN = r"""import Std

namespace CycleCertificates

def price (k : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2*k 0 + 4 + price (fun i => k (i+1)) n

-- The trace predicate represents actual selected subtrees after pulling
-- back the marks. The second hypothesis is the local wave bound.
theorem bound (k : Nat → Nat) (trace : Nat → Nat → Nat → Prop) (endCost : Nat)
    (last : ∀ i b, trace i 0 b → endCost ≤ b)
    (next : ∀ i n b, trace i (n+1) b →
      ∃ j r c, k i ≤ j ∧ j+1 ≤ r ∧ r+(j+3)+c ≤ b ∧ trace (i+1) n c)
    (i n b : Nat) (read : trace i n b) :
    price (fun x => k (i+x)) n + endCost ≤ b := by
  induction n generalizing i b with
  | zero => simpa [price] using last i b read
  | succ n ih =>
    obtain ⟨j,r,c,hj,hr,hc,h⟩ := next _ _ _ read
    have rest := ih (i+1) c h
    rw [price]
    simp only [Nat.add_zero]
    have e : (fun x => k (i+(x+1))) = (fun x => k (i+1+x)) := by
      funext x
      congr 1
      omega
    rw [e]
    omega

theorem noFiniteBound (k : Nat → Nat) (h : Nat)
    (all : ∀ n, price k n ≤ h) : False := by
  have lo (n : Nat) (j : Nat → Nat) : n ≤ price j n := by
    induction n generalizing j with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [price]
      have := ih (fun x => j (x+1))
      omega
  have := lo (h+1) k
  have := all (h+1)
  omega

#print axioms bound
#print axioms noFiniteBound
end CycleCertificates
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(controls(), indent=2))
