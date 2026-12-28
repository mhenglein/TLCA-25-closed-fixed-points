# A closed selector · Lean input

28 December 2026 · [Reproduction](section-replay.md) · [Scope](sections.md)

This first check supplies a section for every curried V and a particular candidate comparison. It does not assert that every fixed point is obtainable from a global section.

SHA-256 `837b7e7c3e8f7807c29839c211ea5c9dcd5f713ebf88c8f980784f5160605977`

```lean
import FrontierResearch.Injective

namespace FrontierResearch.CurriedCheck
open FrontierResearch T Factor Injective
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

/- A closed section exists for every binary closed operator. -/
def selector (V : Closed) : Closed :=
  let body : T (Option (Option Empty)) :=
    ren some (ren some V) ·ₗ var none ·ₗ (var (some none) ·ₗ var none)
  point (lam (lam body))

theorem selectorLaw (V w : Closed) :
    Beta (V ·ₗ w ·ₗ (selector V ·ₗ w)) (selector V ·ₗ w) := by
  unfold selector
  let g : Closed := lam (lam (
    ren some (ren some V) ·ₗ var none ·ₗ (var (some none) ·ₗ var none)))
  change Beta (V ·ₗ w ·ₗ ((point g) ·ₗ w)) ((point g) ·ₗ w)
  have e : Beta ((g ·ₗ point g) ·ₗ w) (V ·ₗ w ·ₗ ((point g) ·ₗ w)) := by
    unfold g
    apply Beta.trans (Beta.app Beta.root .refl)
    apply Beta.trans Beta.root
    simp only [sub, up, plug, BohmSeed.shift, cancel]
    exact .refl
  exact e.symm.trans (Beta.app (pointFixed g) .refl)

/- The requested curried candidate V(w,z)=C(const w,z), with C applied to
   the Church pair because the exact-kernel marker is unary on pairs. -/
def V0 (C : Closed) : Closed :=
  lam (lam (ren some (ren some C) ·ₗ
    box (const (var (some none))) (var none)))

theorem V0Apply (C w z : Closed) :
    Beta (V0 C ·ₗ w ·ₗ z) (C ·ₗ box (const w) z) := by
  unfold V0
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  simp only [sub, subBox, up, plug, BohmSeed.shift, cancel, const]
  exact .refl

theorem V0Section (C w : Closed) :
    Beta (V0 C ·ₗ w ·ₗ (selector (V0 C) ·ₗ w)) (selector (V0 C) ·ₗ w) := by
  exact selectorLaw (V0 C) w

def Collapse (C k : Closed) :=
  ∀ h x, Fixed h x → Beta (C ·ₗ box h x) k

theorem V0kk {C k : Closed} (collapse : Collapse C k) :
    Beta (V0 C ·ₗ k ·ₗ k) k := by
  exact (V0Apply C k k).trans (collapse (const k) k (constApply k k))

end FrontierResearch.CurriedCheck
```
