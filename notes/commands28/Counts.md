# Exact counts before and after feedback · Lean input

28 December 2026 · [Reproduction](inert-replay.md)

After [Variants](Variants.md) and the two earlier inputs listed in the [replay](inert-replay.md). Checks the complete set of fixed classes of all three rows and of every H satisfying the displayed law.

SHA-256 `7dbce759e2d89c18216b825f9328b1c39048f75958f4097a714ceb8aacb1622d`

```lean
namespace FrontierResearch.J28Swap
open T Data Data.E
open Injective (box boxCongr fst)
open CurriedCheck (V0 V0Apply)
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap
set_option autoImplicit false

def two (M : Closed) := c M ⬝ v 1 ⬝ (c M ⬝ v 0 ⬝ v 1)
def three (M : Closed) := c M ⬝ (c M ⬝ v 1 ⬝ v 0) ⬝ v 0
variable {C k V H M z : Closed}

theorem unique (d : Test M k)
    (which : V = M ∨ V = fn2 (two M) ∨ V = fn2 (three M))
    (p : Fixed (V ·ₗ k) z) : Beta k z := by
  rcases which with rfl | rfl | rfl
  · exact collapse V k z d p
  · exact middle d ((use2 (two M) k z).symm.trans p)
  · exact outer d ((use2 (three M) k z).symm.trans p)

theorem oneClass (A a : Closed) (bound : ∀ x, Fixed A x → Beta x a) (x : Closed) :
    Fixed A x ↔ Beta x a := by
  refine ⟨bound _,fun h => ?_⟩
  have e := (bound _ (pointFixed A)).trans h.symm
  exact (Beta.app .refl e.symm).trans ((pointFixed A).trans e)

theorem both (law : Feedback.Law V C H) (cl : Feedback.Collapse C k)
    (which : V = V0 C ∨ V = fn2 (two (V0 C)) ∨ V = fn2 (three (V0 C))) :
    (∀ z, Fixed (V ·ₗ k) z ↔ Beta z k) ∧ (∀ X, Fixed H X ↔ Beta X (box k k)) := by
  have d : Test (V0 C) k := fun t =>
    (V0Apply C t t).trans (cl (const t) t (constApply t t))
  have old (z : Closed) (p : Fixed (V ·ₗ k) z) : Beta z k :=
    (unique d which p).symm
  refine ⟨oneClass _ _ old,oneClass _ _ ?_⟩
  intro X p
  have t := Feedback.fixedTail law cl p
  have a : Fixed (V ·ₗ k) (fst X) :=
    (Beta.app (Beta.app .refl t.symm) .refl).trans (Feedback.projected law p)
  exact (Feedback.fixedShape law cl p).trans (boxCongr (old _ a) .refl)

#print axioms both
end FrontierResearch.J28Swap
```
