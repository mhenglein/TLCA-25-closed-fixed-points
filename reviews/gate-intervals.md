# Review of the hidden gate interval test

16 December 2026 · [Argument](../notes/gate-intervals.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7768509823) · base 765fb06b910bac6bfa6032cd0ae90a791c1c556b

## Adversarial checks and scope

* For finite paths, unlabeled syntax at a join does not justify the induction used in §1. The additive label argument was independently derived and checked on the delayed head step, including firing inside a copied operand and inside the body before it is supplied. The left spine sum increases at the weak head step even if every argument is discarded. Exchanging an internal step with this step preserves the sum of all operand widths before the selected inserted root.
* The [first proposal](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7768707196) overlooked a change of ancestry at the terminal. Independent review also flagged this problem. [The correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7768907960) used the operand I of (39), which travels through the last q of q D D q. That works when we can observe the very same later identity in both histories. The present [§94 version](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7768971682) uses a **whole closed occurrence**, so the path need agree only down to the longer display's terminal root. No choice of a common continuation inside it is needed.
* For the root test, independent review checked that the body computation must terminate and that one must factor the **same numbered path**. Substitution of histories cannot erase a bracket already present in a surviving word. Thus at the naked stop the selected identity and operand are already literal. For a depth zero hit before separation the two forced openings require only that no auxiliary at depth zero can be reached on the literal comparison arm. The note takes a larger margin uniformly.
* For repetition, an independent check obtained the bound W−m per block. It is essential to unroll one common prefix, and to allow prepending the possibly long reductions of auxiliary slots before using their original comparison cost. At equality the initial margin is retained. With W > m the arithmetic alone allows the remaining depths to grow linearly.
* Review of §§1–4 and the trace confirmed the separation of the extra units and recommended stating the induction with arbitrary common initial weights. The revised lemma does this. Separate review of §§5–7 checked the finite negative test and the use of a fresh mark at the shared prefix. The earlier separation proof as a whole has not been reconstructed here.

## Finite controls

Run from the checkout

    python3.12 -B experiments/gate-intervals/trace.py | diff - results/gate-intervals/check.json

The [script](../experiments/gate-intervals/trace.py) uses the earlier de Bruijn engine with a separate named check of each contraction. For all paths through four individual steps in the supplied fixtures, group endpoints by syntax and additive weights. At every path to a node of a repeated endpoint require identical source addresses and width partitions, and reject crossing intervals anywhere in the accumulated family. Includes divergent terms, reductions below binders, duplication and erasure. The [replay](../results/gate-intervals/check.json) has 5,140 contractions including the gate controls, 1,525 duplicating steps, 1,499 below binders, 1,312 labelled endpoints counted across graphs and 85,506 repeated path checks.

In the gate controls B(t) = λs.s t. Use the activation of (39) with these simplified wrappers. At U = (λv.Bʰ[G v]) I, project from a path ending at the I binder, both before and after the next opening. The single interval grows from [0,h] to [0,h+1], so that the shifted [1,h+1] is nested. First preparing the old redex solves the problem. Even ending at a different node, the root of the next call, keeps the last unit inside the closed subterm. All three checks passed at h = 2,…,17. This does not run the actual lists or test a universal fixedness search.

## Lean question

Does the crossing argument still bound a prefix in the presence of two arbitrary suffixes? Does the iteration bound include the endpoint W=m? Both checked in Lean 4.33.1 by stdin, one thread. The first proof used propext, Classical.choice and Quot.sound. The second used propext and Quot.sound. These are arithmetic and list checks, leaving the β and printer arguments informal.

```lean
import Init

-- The old prefix is a list of widths. Extra work at the terminal has
-- its own suffix. The shifted arm contains the same old prefix.
def spans (s : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | n :: ns => (s,s+n) :: spans (s+n) ns

def Safe (l r : List (Nat × Nat)) :=
  ∀ i ∈ l, ∀ j ∈ r, i.1 < j.1 → j.1 < i.2 → i.2 ≤ j.2 → i.2 = j.2

theorem bound (w : List Nat) (s m : Nat) (hm : m > 0)
    (x y : List (Nat × Nat))
    (h : Safe (spans s w ++ x) (spans (s+m) w ++ y)) :
    w.sum ≤ w.length * m := by
  induction w generalizing s with
  | nil => simp
  | cons n ns ih =>
    simp only [spans, List.cons_append] at h
    have hh := h (s,s+n) (.head _) (s+m,s+m+n) (.head _)
    have le : n ≤ m := by simp only at hh; omega
    have tail : Safe (spans (s+n) ns ++ x) (spans (s+n+m) ns ++ y) := by
      rw [show s+n+m=s+m+n by omega]
      intro i hi j hj
      exact h i (.tail _ hi) j (.tail _ hj)
    have := ih (s+n) tail
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem repeatBound (W m N : Nat) (le : W ≤ m)
    (d : Nat → Nat) (start : d 0 ≤ N)
    (project : ∀ i, d (i+1)+m ≤ d i+W) (k : Nat) : d k ≤ N := by
  induction k with
  | zero => exact start
  | succ k ih => have := project k; omega

#print axioms bound
#print axioms repeatBound
```
