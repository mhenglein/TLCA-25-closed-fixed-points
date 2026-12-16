# Review of the first different slot

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7769829269) · [Argument](../notes/first-disagreement.md) · base e025f7f579522a422eca20956561befda85177a3

The two counterexamples came from independent attempts at interval comparison and at postponing reductions in a closed gate. The second suggestion used two fields and a changed printer. The recorded version implements the whole return with two explicit closed generators and a single field. A separate review checked factorization with nonnormal generators, the terminal and application shapes, the minimum argument and the indices of the intermediate front. The check of the first example distinguished the outer and inner binder weights. The second example does not prove anything about separation with the original printer. It forces a large cost on the **transferred choice**. No lower bound on every possible proof of fixedness is asserted.

Run `python3.12 experiments/first-disagreement/trace.py | diff - results/first-disagreement/check.json`. The [trace](../experiments/first-disagreement/trace.py) implements the literal generators and checks each contraction by de Bruijn and named substitution. The [result](../results/first-disagreement/check.json) includes 81 absorbed intervals on 252 contractions with m in 1,2,3 and n in 5,11,17. There are 184 forest contractions for (u,n) in (2,1), (2,3), (3,4). The front and back changes have exactly the same endpoint at the link. Both orders of independent steps give the specified return, and all eight individual transfers agree with the formulas. No randomness. The lower bounds use the ordinary proof for arbitrary reductions.

**Lean question.** Do the lower inequalities for the three kinds of minimum suffice even with both printed alternatives at every level? Write p i for the minimum at Pᵢ, s for S and t j for the chain with j levels above R R. Continue the chain construction for arbitrary j by adding a new outer front Pᵤⱼ at step j. Only j with uj ≤ N are used in the conclusion. The first test used unavailable field notation for transitivity. This corrected Lean 4.33.1 stdin test from formal (`LEAN_NUM_THREADS=1 lake env lean --stdin`) reported `[propext, Classical.choice, Quot.sound]`. It checks the abstract lower bounds. The β analysis giving the premises and the attaining paths are separate.

```lean
namespace SlotCost
theorem costs (N : Nat) (p t : Nat → Nat) (s : Nat)
    (a : ∀ i, min (p i) (min (p N) s) + 1 ≤ p (i+1))
    (b : min (p N) s + 1 ≤ s)
    (u : Nat) (hu : 2 ≤ u) (z : 1 ≤ t 0)
    (step : ∀ j, min (t j) (min (p (u*(j+1))) (min (p N) s)) + 1 ≤ t (j+1)) :
    N ≤ p N ∧ N < s ∧ ∀ j, u*j ≤ N → j+1 ≤ t j := by
  have aux (i : Nat) : i ≤ p i ∨ p N < p i := by
    induction i with
    | zero => exact .inl (Nat.zero_le _)
    | succ i ih =>
      have := a i
      omega
  have n := aux N
  refine ⟨by omega, by omega, ?_⟩
  intro j
  induction j with
  | zero => exact fun _ => z
  | succ j ih =>
    intro bound
    have v := ih (Nat.le_trans (Nat.mul_le_mul_left u (Nat.le_succ j)) bound)
    have w := Nat.mul_le_mul_right (j+1) hu
    have e := aux (u*(j+1))
    have m := step j
    omega
#print axioms costs
end SlotCost
```
