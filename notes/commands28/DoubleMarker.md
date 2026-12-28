# Applying the comparison twice · Lean input

28 December 2026 · [Reproduction](section-replay.md) · [Scope](sections.md)

The equations here need only collapse. The converse tests in the [review](../../reviews/commands28/sections.md) use the exact kernel.

SHA-256 `0a9c7c8d68b7eeb8e74535ceb350abedf67346d8ad78aefa9c419a282654ca7a`

```lean
import FrontierResearch.Injective

namespace FrontierResearch.CurriedCheck.Adverse
open FrontierResearch T Factor Injective BohmSeed
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def Collapse (C k : Closed) :=
  ∀ h x, Fixed h x → Beta (C ·ₗ box h x) k

def m2 (C H X : Closed) := C ·ₗ box H (C ·ₗ box H X)
def m3 (C H X : Closed) := C ·ₗ box (const (C ·ₗ box H X)) X

theorem m2AtFixed {C H X k : Closed} (collapse : Collapse C k)
    (p : Fixed H X) :
    Beta (m2 C H X) (C ·ₗ box H k) := by
  exact Beta.app .refl (boxCongr .refl (collapse H X p))

theorem m2NeedsKey {C H X k : Closed} (collapse : Collapse C k)
    (p : Fixed H X) (hk : Fixed H k) : Beta (m2 C H X) k :=
  (m2AtFixed collapse p).trans (collapse H k hk)

theorem m3AtFixed {C H X k : Closed} (collapse : Collapse C k)
    (p : Fixed H X) :
    Beta (m3 C H X) (C ·ₗ box (const k) X) := by
  exact Beta.app .refl (boxCongr (constCongr (collapse H X p)) .refl)

theorem m3NeedsInput {C H X k : Closed} (collapse : Collapse C k)
    (p : Fixed H X) (hx : Fixed (const k) X) : Beta (m3 C H X) k :=
  (m3AtFixed collapse p).trans (collapse (const k) X hx)

end FrontierResearch.CurriedCheck.Adverse
```
