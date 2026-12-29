# Why tree shape cannot identify an input · Lean input

28 December 2026 · [Reproduction](probes-replay.md)

[Independent checks and subsequent repairs](../../reviews/keys28/probes.md). This control is separate from the final proof.

SHA-256 `fc88eed6922e93bf705a883a066b3a48c33103923482e8f877b2f8754f2227ec`

```lean
import FrontierResearch.FixedTraces.Positions

/- K28/Qkeys: corrected strict test.  See ShapeGap.src for the first
   intentionally failed elaboration; this version removes the impossible
   fixed-parameter binder case and uses a direct rigid-variable proof. -/
namespace FrontierResearch.K28Qkeys2
open FrontierResearch
open T

local infixl:70 " ·ₗ " => T.app

inductive Shape : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x y : A) : Shape (var x) (var y)
  | app {A : Type} {m n p q : T A} :
      Shape m p → Shape n q → Shape (m ·ₗ n) (p ·ₗ q)
  | lam {A : Type} {m n : T (Option A)} :
      Shape m n → Shape (lam m) (lam n)

theorem redVar {A : Type} {x y : A} (h : Red (var x) (var y)) : x = y := by
  have rigid : Rigid (var x) := by
    intro _ p
    cases p
    rfl
  have e : var y = var x := rigid.eq h
  exact (T.var.inj e).symm

/- No binder case is needed for the counterexample: this is the local marker
   relation at the selected site.  Binder closure is a separate obligation. -/
inductive Marked {A : Type} (m : A) (D : T A → Prop) : T A → T A → Prop where
  | var {x : A} (h : x ≠ m) : Marked m D (var x) (var x)
  | app {l r s t : T A} :
      Marked m D l s → Marked m D r t → Marked m D (l ·ₗ r) (s ·ₗ t)
  | marker {s : T A} : D s → Marked m D (var m) s

theorem markerCarriesD {A : Type} {m : A} {D : T A → Prop} {s : T A}
    (h : Marked m D (var m) s) : D s := by
  cases h with
  | var h => exact (h rfl).elim
  | marker h => exact h

def source : T Bool := var false
def packedPrint : T Bool := lam (var none)
def badRight : T Bool := var true
def Origin (z : T Bool) : Prop :=
  Red source z ∨ Red packedPrint z

theorem badRight_not_origin : ¬ Origin badRight := by
  intro h
  rcases h with h | h
  · have e : false = true := redVar h
    cases e
  · have rigid : Rigid (packedPrint : T Bool) := by
      intro _ p
      cases p with
      | lam p => cases p; rfl
    have e : badRight = packedPrint := rigid.eq h
    cases e

theorem shape_counterexample :
    Shape source badRight ∧ ¬ Origin badRight := by
  exact ⟨.var _ _, badRight_not_origin⟩

theorem no_marked_bad_right :
    ¬ Marked false Origin (var false) badRight := by
  intro h
  exact badRight_not_origin (markerCarriesD h)

theorem origin_downward {u v : T Bool} (h : Origin u) (r : Red u v) : Origin v := by
  rcases h with h | h
  · exact .inl (h.trans r)
  · exact .inr (h.trans r)

end FrontierResearch.K28Qkeys2
```
