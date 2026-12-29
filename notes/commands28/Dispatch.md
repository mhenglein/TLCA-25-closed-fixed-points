# Closed dispatch · Lean input

28 December 2026 · [Reproduction](tree-replay.md) · [Scope](systems.md)

After [the earlier input](Obs.md), apply the theorem on recurrent readings to the explicit closed observation λu.D u t. This rules out the strong dispatch condition at the two commands. It does not derive such a condition from a failed lift.

SHA-256 `9b8cadaca4c95d926bf01c5ee6e2d43b7ae96f2c559b2ff5497fde71aea1ddd1`

```lean
/- The previous abstract challenge quantified over all set maps.
Here the observation must be represented by an actual closed term. -/
namespace J28
open FrontierResearch T Spectrum Recurrence
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

theorem dispatchClosed {F A B D t b : Closed} (h : Two F A B)
    (r : Recurrent t) (ne : ¬ Beta b t)
    (left : Beta (D ·ₗ A ·ₗ t) t) (right : Beta (D ·ₗ B ·ₗ t) b) : False := by
  let p : Closed := lam (ren some D ·ₗ var none ·ₗ ren some t)
  have e (x : Closed) : Beta (p ·ₗ x) (D ·ₗ x ·ₗ t) := by
    refine Beta.trans Beta.root ?_
    simp only [sub,plug,cancel]
    exact .refl
  have s := equalRead h ((e A).trans left) r
  exact ne (right.symm.trans ((e B).symm.trans s))

#print axioms dispatchClosed
end J28
```
