# Admin control · Lean input

28 December 2026 · [Reproduction](absence-replay.md)

A separate review control with a different criterion from the final theorem. See [discussion](../../reviews/commands28/absence.md).

SHA-256 `dcba864943e6b106242ced3bc56b61f927a305a27922dd4b83d42e49f4582436`

```lean
import FrontierResearch.Generator

namespace FrontierResearch.SingleCallCheck
open T
open Factor
local infixl:70 " ·ₗ " => T.app

/- A normal two-binder wrapper and a normal one-binder target. -/
def W : Closed := ident
def A : Closed := lam (lam (var none))
def Q : Closed := (A ·ₗ A) ·ₗ W

theorem A_normal : normal A = true := by
  simp [A, normal]

theorem W_normal : normal W = true := by
  rfl

theorem A_not_W : ¬ Beta A W := by
  intro h
  have e := rigidBeta (normalRigid A_normal)
    (normalRigid W_normal) h
  cases e

theorem first_root_is_free : ¬ ∃ z, Red A z ∧ Beta z W := by
  rintro ⟨z, r, e⟩
  exact A_not_W (r.sound.trans e)

theorem wrapper_reduces : Beta Q W := by
  unfold Q A W
  apply Beta.trans (Beta.app Beta.root .refl)
  exact Beta.root

#print axioms first_root_is_free
#print axioms wrapper_reduces
end FrontierResearch.SingleCallCheck
```
