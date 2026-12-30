# lift.lean

Historical Lean input for coordinator/power-review. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Recurrence
open FrontierResearch FrontierResearch.T

-- Can a merged reduct be lifted to one separated endpoint before
-- choosing any fillings, including open ones and repeated occurrences?
theorem powerReviewReplay {A B : Type} (m : T A) (merge : A → B)
    {j : T B} (h : Red (ren merge m) j) :
    ∃ k : T A, Red m k ∧ j = ren merge k ∧
      ∀ {C : Type} (fill : A → T C), Red (sub fill m) (sub fill k) := by
  obtain ⟨k, d, eq⟩ := Recurrence.unrename m h
  refine ⟨k, d, eq, ?_⟩
  intro C fill
  exact d.map (fun p => p.subst (fun a => Par.refl (fill a)))

#print powerReviewReplay
#print axioms powerReviewReplay

```
