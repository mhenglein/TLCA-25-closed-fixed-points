# EtaCommon control · Lean input

28 December 2026 · [Reproduction](late-replay.md)

A separate review control. See [discussion](../../reviews/commands28/late.md).

SHA-256 `9161ed13f768ddd76a2442153fb9fb47f7435f56487cfbce4fba55a516dcefb1`

```lean
import FrontierResearch.Factor

namespace FrontierResearch.UniversalAudit
open T
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def W0 (t : Closed) : Closed := lam (ren some t ·ₗ var none)

def op : T (Option (Option Empty)) :=
  lam (var (some (show Option (Option Empty) from none)) ·ₗ var none)

def arg : T (Option (Option Empty)) :=
  var (some (show Option Empty from none))

def Universal (op arg : T (Option (Option Empty))) (W : Closed → Closed) : Prop :=
  ∀ t : Closed, ∃ σ : Option (Option Empty) → Closed,
    Beta (sub σ op) (W t) ∧ Beta (sub σ arg) (W t)

theorem eta_of_abstraction {b : T (Option Empty)} :
    Beta (lam (ren some (lam b) ·ₗ var none)) (lam b) := by
  exact .lam (Factor.openBinder .refl)

theorem administrative_universal : Universal op arg W0 := by
  intro t
  refine ⟨fun _ => W0 t, ?_, ?_⟩
  · unfold op W0
    change Beta (lam (ren some (W0 t) ·ₗ var none)) (W0 t)
    exact .lam (Factor.openBinder .refl)
  · unfold arg W0
    exact .refl

theorem administrative_universal_for_any_abstraction
    (W : Closed → Closed) (hW : ∀ t, ∃ b, W t = lam b) :
    Universal op arg W := by
  intro t
  refine ⟨fun _ => W t, ?_, ?_⟩
  · unfold op
    change Beta (lam (ren some (W t) ·ₗ var none)) (W t)
    obtain ⟨b, hb⟩ := hW t
    rw [hb]
    exact .lam (Factor.openBinder .refl)
  · unfold arg
    exact .refl

end FrontierResearch.UniversalAudit

#print axioms FrontierResearch.UniversalAudit.administrative_universal
#print axioms FrontierResearch.UniversalAudit.administrative_universal_for_any_abstraction
```
