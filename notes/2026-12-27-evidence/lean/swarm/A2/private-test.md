# private-test.lean

Historical Lean input for swarm/A2. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
namespace A2
open FrontierResearch T
local infixl:70 " ⬝ " => T.app
def Sol (H G x y : Closed) : Prop :=
  Beta x (H ⬝ x ⬝ y) ∧ Beta y (G ⬝ x ⬝ y)

theorem feedback (H G s t : Closed)
    (hs : ∀ x : Closed, Beta (s ⬝ x) (G ⬝ x ⬝ (s ⬝ x)))
    (ht : ∀ y : Closed, Beta (t ⬝ y) (H ⬝ (t ⬝ y) ⬝ y)) :
    ∃ x y : Closed, Sol H G x y ∧ Beta y (s ⬝ x) ∧ Beta x (t ⬝ y) := by
  let f : Closed := lam (ren some t ⬝ (ren some s ⬝ var none))
  let x := point f
  have b : Beta x (t ⬝ (s ⬝ x)) := by
    refine (pointFixed f).symm.trans ?_
    change Beta (app (lam _) x) _
    apply Beta.trans Beta.root
    simp only [sub, plug, cancel]
    exact .refl
  refine ⟨x, s ⬝ x, ⟨?_, hs x⟩, .refl, b⟩
  exact (b.trans (ht (s ⬝ x))).trans (.app (.app .refl b.symm) .refl)
#print axioms feedback
end A2

```
