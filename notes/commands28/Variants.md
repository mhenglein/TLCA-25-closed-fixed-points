# Two nested comparisons · Lean input

28 December 2026 · [Reproduction](inert-replay.md)

After [Swap](Swap.md). Also checks the stated limit on decoding two inputs.

SHA-256 `6de4179c3c2e7a3c4f8a20cc0d63397604a7762b6214992f97819591d5ce00b1`

```lean
namespace FrontierResearch.J28Swap
open T Data Data.E
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap
set_option autoImplicit false

def Test (M a : Closed) := ∀ t, Beta (M ·ₗ t ·ₗ t) a

def twist (M a : Closed) := c M ⬝ c a ⬝ (c M ⬝ v 0 ⬝ v 1)
def fork (M a : Closed) :=
  c M ⬝ (c M ⬝ c a ⬝ v 0) ⬝ (c M ⬝ (c M ⬝ v 1 ⬝ v 0) ⬝ v 0)
variable {M a b : Closed}

theorem middle (d : Test M a) (hit : Beta (M ·ₗ a ·ₗ (M ·ₗ b ·ₗ a)) b) :
    Beta a b := by
  apply collapse (fn2 (twist M a)) a b
  · intro t
    exact (use2 (twist M a) t t).trans
      ((congr₂ M (show Beta a a from .refl) (d t)).trans (d a))
  · exact (use2 (twist M a) a b).trans hit

theorem outer (d : Test M a) (hit : Beta (M ·ₗ (M ·ₗ a ·ₗ b) ·ₗ b) b) :
    Beta a b := by
  apply collapse (fn2 (fork M a)) a b
  · intro t
    have e : Beta (M ·ₗ (M ·ₗ t ·ₗ t) ·ₗ t) (M ·ₗ a ·ₗ t) := .app (.app .refl (d t)) .refl
    exact (use2 (fork M a) t t).trans
      ((congr₂ M (show Beta (M ·ₗ a ·ₗ t) _ from .refl) e).trans (d _))
  · exact (use2 (fork M a) a b).trans ((Beta.app .refl hit).trans hit)

theorem noReadback {x y G : Closed} (d : Test M a) (e : Beta (G ·ₗ a) x)
    (r : Beta (G ·ₗ (M ·ₗ x ·ₗ y)) y) : Beta x y := by
  let body := c G ⬝ (c M ⬝ v 1 ⬝ v 0)
  apply collapse (fn2 body) x y
  · intro t
    exact (use2 body t t).trans ((Beta.app .refl (d t)).trans e)
  · exact (use2 body x y).trans r

#print axioms middle
#print axioms outer
#print axioms noReadback
end FrontierResearch.J28Swap
```
