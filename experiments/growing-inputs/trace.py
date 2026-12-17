"""Increasing arguments in two installed lists. Python 3.12, or --stdin for Lean."""
from collections import Counter
from functools import cache
import json
from pathlib import Path
import runpy
import sys

root = Path(__file__).resolve().parents[2]
if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    source = root / "formal/FrontierResearch/PeriodicOpen/Bounds.lean"
    print(source.read_text().split("theorem pullRounds", 1)[0])
    print("""end FrontierResearch.PeriodicOpen.Bounds
namespace FrontierResearch.Growing
open T Recurrence Directed.Budget PeriodicOpen.Bounds
variable {X x U : Nat → T Empty} {l b g : Nat}

theorem excludes (grows : ∀ i y, Red (X i) y → i ≤ nodes y)
    (bounded : ∀ i, nodes (x i) ≤ b)
    (descent : ∀ i, Compare l (x i) (X i) → Compare l (x (i+1)) (X (i+1)))
    (initial : Compare l (x 0) (X 0)) : False := by
  have all : ∀ i, Compare l (x i) (X i) := Nat.rec initial descent
  obtain ⟨y,h,r⟩ := all (bound l b + 1)
  exact Nat.not_succ_le_self _ (Nat.le_trans (grows _ y r) (roundsBound h (bounded _)))

def charge (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => charge r n + r n

theorem rate {r : Nat → Nat}
    (price : ∀ i p, Compare p (X 0) (X i) → g*i ≤ p)
    (descent : ∀ i p, Compare p (x i) (X i) → Compare p (U i) (X (i+1)))
    (back : ∀ i, Compare (r i) (x (i+1)) (U i))
    (initial : Compare l (x 0) (X 0)) (other : Compare b (X 0) (x 0))
    (n : Nat) (ret : x n = x 0) : g*n ≤ b+l+charge r n := by
  have all : ∀ i, Compare (l+charge r i) (x i) (X i) := by
    intro i
    induction i with
    | zero => exact initial
    | succ i ih =>
      rw [charge,←Nat.add_assoc,Nat.add_comm _ (r i)]
      exact (back i).right (descent i _ ih)
  have h := all n
  rw [ret] at h
  rw [Nat.add_assoc]
  exact price n _ (other.right h)

theorem amortize {cost len overhead : Nat}
    (h : ∀ m, g*(len*m) ≤ overhead+cost*m) : g*len ≤ cost := by
  apply Nat.le_of_not_lt
  intro a
  have p := Nat.mul_le_mul_right (overhead+1) a
  have q := h (overhead+1)
  rw [←Nat.mul_assoc] at q
  rw [Nat.succ_mul] at p
  omega

#print axioms excludes
#print axioms rate
#print axioms amortize
end FrontierResearch.Growing""")
    raise SystemExit

base = runpy.run_path(str(root / "experiments/history-actions/trace.py"))
app, lam, pair, gen, lift, one, need, I, K, omega = (
    base[k] for k in "app lam pair gen lift one need I K omega".split())
redex, subst = base["redex"], base["lib"]["subst"]
counts = Counter()


def installed(z, b=None):
    f, g = gen(b is not None, True), gen(b is not None, False)
    cs = [] if b is None else [b]
    zero = lam(2, 0)
    tail = app(g, f, g, zero, *cs)
    return lam(1, app(f, f, g, zero, *cs, app(0, lift(z, 1)), tail))


B = installed(omega)


def layer(z):
    return pair(installed(z), installed(z, B))


@cache
def parallel(t):
    """All outcomes of one reflexive parallel beta round, on the seed only."""
    if isinstance(t, int):
        return frozenset([t])
    if len(t) == 1:
        return frozenset((u,) for u in parallel(t[0]))
    a, b = map(parallel, t)
    out = {(u, v) for u in a for v in b}
    if redex(t):
        out.update(subst(u[0], v) for u in a for v in b)
    return frozenset(out)


def exact(seed, goal, width, steps, heads):
    # Until the required frame count, no state can even have the target
    # number of permanent frames in the final-operand chain.
    current = {seed}
    for _ in range(width * steps):
        for t in current:
            q = t
            for _ in range(steps):
                if not (isinstance(q, tuple) and len(q) == 2 and
                        q[0] in heads):
                    break
                q = q[1]
            else:
                raise AssertionError("premature frame count")
        counts["states_before_goal"] += len(current)
        current = set().union(*(parallel(t) for t in current))
    need(goal in current, "unreachable priced advance")
    counts["price_tests"] += 1


def check(g, t):
    def frame(q):
        return app(omega, t, q)

    ids = [I] * (g-1)
    D = lam(g, frame(app(0, *ids, 0)))
    seed = app(D, *ids, D)
    V = lam(2, layer(app(1, 1, frame(0))))
    a = seed
    for k in range(4):
        x = app(V, V, a)
        nxt = app(V, V, frame(a))
        exposed = one(one(x, (0,)), ())
        need(exposed == layer(nxt), "two-step literal split")
        counts["head_steps"] += 2
        for j in reversed(range(g)):
            x = one(x, (1,)*(k+1) + (0,)*j)
            counts["argument_steps"] += 1
        need(x == nxt, "literal growth")
        counts["splits"] += 1
        a = frame(a)
        exact(seed, a, g, k+1, {app(omega, v) for v in parallel(t)})


if __name__ == "__main__":
    for width in range(1, 5):
        for tag in (I, K, omega, app(omega, I), app(I, omega)):
            check(width, tag)
    print(json.dumps(counts, sort_keys=True, indent=2))
