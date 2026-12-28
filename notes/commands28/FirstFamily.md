# An arbitrary operator at the marker · Lean input

28 December 2026 · [Reproduction](section-replay.md) · [Scope](sections.md)

This first test does not construct a classifier. See the combined [exact example](Together.md).

SHA-256 `f71a8ce8dc9fda68b28c4e7c9d92803758110c0f3ce805543aa5617772893f8b`

```lean
import FrontierResearch.ClosedChoices.Main
namespace J28
open FrontierResearch FrontierResearch.T FrontierResearch.Histories
open FrontierResearch.ClosedChoices
local infixl:70 " ·ₗ " => T.app

def applyOp : Closed := lam (lam (var (some none) ·ₗ var none))

theorem applyOp_apply (w x : Closed) : Beta (applyOp ·ₗ w ·ₗ x) (w ·ₗ x) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  simp only [sub, up, plug]
  rw [cancel]
  exact Beta.refl

theorem obstruction :
    ∃ V k z : Closed, Fixed k z ∧
      ¬ ∃ f : Closed, Beta (f ·ₗ k) z ∧
        ∀ w : Closed, Beta (V ·ₗ w ·ₗ (f ·ₗ w)) (f ·ₗ w) := by
  obtain ⟨C,hInf,hDef,hAll⟩ := Main.pointwise
  obtain ⟨u,hu,hsep⟩ := hInf
  by_cases h0 : Beta (u 0) (Stages.Y ·ₗ C)
  · have h1 : ¬ Beta (u 1) (Stages.Y ·ₗ C) := by
      intro h
      have e : (0 : Nat) = 1 := hsep 0 1 (h0.trans h.symm)
      exact Nat.zero_ne_one e
    refine ⟨applyOp,C,u 1,hu 1,?_⟩
    intro bad
    obtain ⟨f,fk,hf⟩ := bad
    have hr : ∀ F : Closed, Repeats F (f ·ₗ F) := by
      intro F
      refine ⟨0,0,?_⟩
      exact (hf F).symm.trans (applyOp_apply F (f ·ₗ F))
    exact h1 (fk.symm.trans (hAll f hr))
  · refine ⟨applyOp,C,u 0,hu 0,?_⟩
    intro bad
    obtain ⟨f,fk,hf⟩ := bad
    have hr : ∀ F : Closed, Repeats F (f ·ₗ F) := by
      intro F
      refine ⟨0,0,?_⟩
      exact (hf F).symm.trans (applyOp_apply F (f ·ₗ F))
    exact h0 (fk.symm.trans (hAll f hr))
end J28
#print axioms J28.obstruction
```
