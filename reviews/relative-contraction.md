# Checks for relative contraction and the fixed counts

16 December 2026 · [Proof note](../notes/relative-contraction.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759362433) · local base ed10f14557dd709d10784a604d2ae647197a1731

**Status.** Ordinary arguments and a conditional Lean check on the finite descent. The oracle spectrum in §3–4 assumes actual finite exhaustion. No such example is known for one operator. The two-equation control uses the ordinary theorem in [closed arguments](../notes/closed-arguments.md) and the rule construction for a conjunction. It does not certify any new β count for a single equation.

## Review and limits

* Separate independent readings covered §§1–4 and §§3–5. The relative contraction list uses disjoint proof addresses and both the ordinary proofs and the proofs with rules. Its precondition is β-validity of K. The cancellation of J itself cannot be included by presuming that very precondition. H cancellation enters only after H has been built. The [earlier packet check](passive-recursion.md) did not cover ground Horn rules.
* On (4) a genuine new equality of T needs to be hardcoded. An atom is only needed in the lower bound on U. No method to find either from a theory index is asserted. Complementing the forced bit yields binary diagonal avoidance even when the diagonal program gives a value outside the two bits, since then either bit differs. The upper-bound tree allows every binary choice to be a projection. This is expressible by forbidding a finite pattern, in contrast to the requirement of being maximal.
* For products a common selector is essential. Separate consistency witnesses would not guarantee a surjection onto the product. At k=1 we use a binary starting equation, not the unary diagonal. On names, literal padding in the back-and-forth belongs in the search. Each cyclic shift moves every assignment because the parts together cover a nonzero unit, even when some parts are empty.
* The dense order was checked by replacing induction over all earlier stages with descent among finitely many possibly bad instructions. All proof rules accessed at a given premise have **the same literal premise**, apart from the independent initial theory. Neither new localizations nor cancellation for the final H are allowed in a stage certificate. Rules for every G use G in the delay code. Their validity does not depend on the theorem later applied to one chosen G.
* The decisive failed shortcut would use the very output rule among the certificates of its requested target. A failure could then point back to itself. The solution outside the earlier image is fixed only in the final quotient and has no β-fixed forward iterate. Its new β history does not settle the original question.

## Finite controls

Run `python3.12 experiments/relative-contraction/trace.py` with Python 3.12.4 and compare to the [stored stdout](../results/relative-contraction/control.json). The [script](../experiments/relative-contraction/trace.py) compares direct fixed-point enumeration on finite products to closure of the diagonal anchors under replacing one coordinate. Each component has a two-cycle and an extra nonperiodic input as well as n fixed points. All 12 cases for n from 2 to 4 and k from 1 to 4 agreed with the count nᵏ, and the uniform cyclic move has no fixed point. Diagonal anchors alone give strictly fewer points for k>1. These are set calculations, with no claim to model λ-calculus.

All 7! orders of the first seven instructions and nine cutoffs were tested by iteratively pruning impossible dependencies. The 45,360 cases exhausted the candidate sets in 176,400 pruning rounds total. The self-loop negative control survives when strict descent is dropped. No randomness. SHA-256 of script and output

    35d60d791879c9c6ab4f327eef7496a3fce77a27cca93c2a7e7624c3d7781412
    830f7e6b0e0658a9adb11f3f53b66ad1d39205fd718bef1397dfcf0fdca19a5f

## Lean stdin

Question · Can a strict order with no well-foundedness hypothesis support the soundness argument if every failing instruction has bounded code? Run this input from `formal/` using `lake env lean --stdin`, pinned Lean 4.33.1, one thread. PASS. The axiom report for `DenseRules.localBound` was `[propext, Quot.sound]`. The check needs the bound and an earlier failed instruction for every failure. The proof note establishes these hypotheses for a true β premise in ordinary mathematics. The encoding of proof syntax, diagonal procedures and count statements are outside this check.

```lean
import Std
namespace DenseRules

def Below (bad : Nat → Prop) (lt : Nat → Nat → Prop) (n : Nat) :=
  ∀ i, i < n → bad i → ∃ j, j < n ∧ bad j ∧ lt j i

theorem noBad {bad : Nat → Prop} {lt : Nat → Nat → Prop}
    (irrefl : ∀ i, ¬ lt i i)
    (tr : ∀ i j k, lt i j → lt j k → lt i k)
    (n : Nat) (h : Below bad lt n) : ∀ i, i < n → ¬bad i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have step (i : Nat) (hi : i < n+1) (bi : bad i) :
        ∃ j, j < n ∧ bad j ∧ lt j i := by
      obtain ⟨j,hj,bj,l⟩ := h i hi bi
      by_cases e : j = n
      · subst j
        obtain ⟨k,hk,bk,r⟩ := h n hj bj
        have ne : k ≠ n := by
          intro eq
          subst k
          exact irrefl n r
        exact ⟨k,by omega,bk,tr k n i r l⟩
      · exact ⟨j,by omega,bj,l⟩
    have smaller : Below bad lt n := fun i hi => step i (by omega)
    intro i hi bi
    obtain ⟨j,hj,bj,_⟩ := step i hi bi
    exact ih smaller j hj bj

theorem localBound {bad : Nat → Prop} {lt : Nat → Nat → Prop}
    (irrefl : ∀ i, ¬ lt i i)
    (tr : ∀ i j k, lt i j → lt j k → lt i k)
    (n : Nat) (bound : ∀ i, bad i → i < n)
    (pred : ∀ i, bad i → ∃ j, bad j ∧ lt j i) (i : Nat) : ¬ bad i := by
  have h : Below bad lt n := by
    intro k _ bk
    obtain ⟨j,bj,l⟩ := pred k bk
    exact ⟨j,bound j bj,bj,l⟩
  exact fun b => noBad irrefl tr n h i (bound i b) b

#print axioms localBound
end DenseRules
```
