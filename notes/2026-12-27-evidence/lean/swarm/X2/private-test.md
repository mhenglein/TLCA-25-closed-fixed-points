# private-test.lean

Historical Lean input for swarm/X2. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Spectrum
namespace FrontierResearch.X2
open T Spectrum
local infixl:70 " ·ₗ " => T.app
-- If a test covers every off-key solution, can diagonal feedback admit a
-- non-key solution or lose a requested fixed class at the key?
theorem filterIff (R K q : Closed) (P : Closed → Prop) (D : Closed → Closed → Prop)
    (cover : ∀ t z, ¬ Beta t K → Fixed (R ·ₗ t) z → D t z)
    (stable : ∀ t z, Beta t K → D t z → D K z)
    (test : ∀ z, Beta (q ·ₗ z) K ↔ P z ∨ D K z ∨ D (q ·ₗ z) z)
    (z : Closed) :
    Fixed (R ·ₗ (q ·ₗ z)) z ↔ Fixed (R ·ₗ K) z ∧ (P z ∨ D K z) := by
  constructor
  · intro h
    have e : Beta (q ·ₗ z) K := by
      by_cases a : Beta (q ·ₗ z) K
      · exact a
      · exact (test z).mpr (.inr (.inr (cover _ _ a h)))
    refine ⟨(fixedCongr (.app .refl e) .refl).mp h, ?_⟩
    rcases (test z).mp e with p|d|d
    · exact .inl p
    · exact .inr d
    · exact .inr (stable _ _ e d)
  · rintro ⟨h,u⟩
    have e := (test z).mpr (u.imp_right Or.inl)
    exact (fixedCongr (.app .refl e) .refl).mpr h
#print axioms filterIff
#check Spectrum.stepIff
#check Spectrum.every
end FrontierResearch.X2

```
