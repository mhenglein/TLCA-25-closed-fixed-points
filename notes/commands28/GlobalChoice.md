# A global section and the extra value · Lean input

28 December 2026 · [Reproduction](dual-replay.md)

See [the argument](dual.md) and [the scope of the independent tests](../../reviews/commands28/dual.md).

SHA-256 `b0f43b7bb5f00275a575773b2dc71bdf4268908c4790fbd3711abb38c669124b`

```lean
/- Own-row selection control copied as a minimal private stdin test.
   This proves only the diagonal-section implication. -/

import FrontierResearch.Injective

namespace TLCA25DiagCollapse
open FrontierResearch T Factor Injective
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {V f k B : Closed}

def Fixed (F X : Closed) : Prop := Beta (F ·ₗ X) X

theorem diagonalSection
    (only : ∀ t, Fixed (V ·ₗ t) t → Beta t k)
    (s : ∀ t, Fixed (V ·ₗ t) (f ·ₗ t)) : Beta (f ·ₗ k) k := by
  let t := point f
  have p : Beta (f ·ₗ t) t := pointFixed f
  have a : Fixed (V ·ₗ t) t := (Beta.app .refl p.symm).trans ((s t).trans p)
  have e := only t a
  exact (Beta.app .refl e).symm.trans (p.trans e)

variable (A B : Closed)

theorem hypothetical_row_separation
    (only : ∀ t, Fixed (V ·ₗ t) t → Beta t A)
    (s : ∀ t, Fixed (V ·ₗ t) (f ·ₗ t))
    (atA : Beta (f ·ₗ A) B) : Beta B A := by
  exact atA.symm.trans (diagonalSection only s)

end TLCA25DiagCollapse

#print axioms TLCA25DiagCollapse.diagonalSection
#print axioms TLCA25DiagCollapse.hypothetical_row_separation
```
