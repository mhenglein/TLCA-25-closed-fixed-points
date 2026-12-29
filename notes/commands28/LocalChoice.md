# A selection rule on a restricted domain · Lean input

28 December 2026 · [Reproduction](dual-replay.md)

See [the argument](dual.md) and [the scope of the independent tests](../../reviews/commands28/dual.md).

SHA-256 `7def97cacdede2f59c8a7168b8c69db51a0741ac86021e11f7557115f6e0348a`

```lean
/- Restricted own-row selection: if one V-step lands in the domain on which
   the section is correct, the same diagonal conclusion follows. -/

import FrontierResearch.Injective

namespace TLCA25DiagCollapse
open FrontierResearch T Factor Injective
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {V f k : Closed}

def FixedR (F X : Closed) : Prop := Beta (F ·ₗ X) X

theorem diagonalRestricted
    (dom : Closed → Prop)
    (into : ∀ t z x, Beta (V ·ₗ t ·ₗ z) x → dom x)
    (only : ∀ t, FixedR (V ·ₗ t) t → Beta t k)
    (s : ∀ t, dom t → FixedR (V ·ₗ t) (f ·ₗ t)) : Beta (f ·ₗ k) k := by
  let g := lam (ren some V ·ₗ var none ·ₗ (ren some f ·ₗ var none))
  let t := point g
  have u : Beta (g ·ₗ t) (V ·ₗ t ·ₗ (f ·ₗ t)) := by
    unfold g
    apply Beta.trans Beta.root
    simp only [sub, plug, cancel]
    exact .refl
  have e := u.symm.trans (pointFixed g)
  have d := s _ (into _ _ _ e)
  have a : Beta (f ·ₗ t) t := d.symm.trans e
  have et := only t ((Beta.app .refl a.symm).trans e)
  exact (Beta.app .refl et).symm.trans (a.trans et)

end TLCA25DiagCollapse

#print axioms TLCA25DiagCollapse.diagonalRestricted
```
