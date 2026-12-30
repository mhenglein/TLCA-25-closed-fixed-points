# private-test.lean

Historical Lean input for swarm/R2. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Canonical
namespace FrontierResearch.R2
open T
local infixl:70 " ·ₗ " => T.app
variable {r G H K b A Y u : Closed}
-- r = q u, G = Q u, H = Hrow. No normalization assumption.
def tie (r X : Closed) := point (lam (ren some r ·ₗ (ren some X ·ₗ var none)))
theorem tied (r X : Closed) : Beta (r ·ₗ (X ·ₗ tie r X)) (tie r X) := by
  refine Beta.trans (Beta.symm ?_) (pointFixed (lam (ren some r ·ₗ (ren some X ·ₗ var none))))
  apply Beta.trans Beta.root
  simp only [sub, cancel, plug]
  exact .refl
theorem transfer (run : ∀ z, Beta (G ·ₗ z) (H ·ₗ (r ·ₗ z) ·ₗ z)) (X : Nat → Closed)
    (choose : ∀ n c, Fixed (H ·ₗ c) (X n ·ₗ c))
    (sep : ∀ c i j, Beta (X i ·ₗ c) (X j ·ₗ c) → i = j) : Infinite G := by
  refine ⟨fun n => X n ·ₗ tie r (X n), ?_, ?_⟩
  · intro n
    exact (run _).trans ((Beta.app (.app .refl (tied r (X n))) .refl).trans (choose n _))
  · intro i j e
    have d := (tied r (X i)).symm.trans ((Beta.app (.refl (m := r)) e).trans (tied r (X j)))
    exact sep _ i j (e.trans (.app .refl d.symm))
theorem cover (run : ∀ z, Beta (G ·ₗ z) (H ·ₗ (r ·ₗ z) ·ₗ z))
    (off : ∀ c z, ¬ Beta c K → Fixed (H ·ₗ c) z → Beta z (b ·ₗ c))
    (test : ∀ z, Beta (r ·ₗ z) K ↔
      (Beta u A ∧ Beta z A) ∨ Beta z Y ∨ Beta z (b ·ₗ (r ·ₗ z)))
    (y : Beta (b ·ₗ K) Y) (fa : Fixed (H ·ₗ K) A) (fy : Fixed (H ·ₗ K) Y)
    (z : Closed) : Fixed G z ↔ (Beta u A ∧ Beta z A) ∨ Beta z Y := by
  constructor
  · intro h
    have f := (run z).symm.trans h
    have k : Beta (r ·ₗ z) K := by
      by_cases a : Beta (r ·ₗ z) K
      · exact a
      · exact (test z).mpr (.inr (.inr (off _ _ a f)))
    rcases (test z).mp k with a | b' | t
    · exact .inl a
    · exact .inr b'
    · exact .inr (t.trans ((Beta.app .refl k).trans y))
  · intro h
    have k := (test z).mpr (h.elim Or.inl (fun w => .inr (.inl w)))
    apply (run z).trans
    rcases h with ⟨_,e⟩ | e
    · exact (Beta.app (.app .refl k) e).trans (fa.trans e.symm)
    · exact (Beta.app (.app .refl k) e).trans (fy.trans e.symm)
#print axioms transfer
#print axioms cover
#check Canonical.collapse
#print axioms Canonical.collapse
end FrontierResearch.R2

```
