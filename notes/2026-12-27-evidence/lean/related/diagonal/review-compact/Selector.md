# Selector.lean

Historical Lean input for related/diagonal/review-compact. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Shorten
/- Test a semantic risk, on actual finite beta terms: could a nonprojection
   e satisfy the displayed diagonal without eta? No head oracle or assumption
   of extensionality is used. -/
namespace CheckSelector
open FrontierResearch FrontierResearch.T FrontierResearch.Recurrence
set_option autoImplicit false
variable {A : Type}

def fresh (e : T A) : T (Option A) := app (ren some e) (var none)

theorem restore (b : T (Option A)) :
    sub (plug (var none)) (ren (Option.map some) b) = b := by
  rw [subRen]
  have h : (fun x : Option A => plug (var none) (Option.map some x)) = var := by
    funext x
    cases x <;> rfl
  rw [h,subId]

theorem peel {e : T A} {t : T (Option A)} (h : Red (fresh e) t)
    (stop : ∀ a b, t ≠ app a b) : Red e (lam t) := by
  generalize eq : fresh e = z at h
  induction h generalizing e with
  | refl => exact (stop _ _ eq.symm).elim
  | step a r ih =>
    rw [← eq, fresh] at a
    generalize ee : ren some e = z at a
    cases a with
    | app l v =>
      cases v
      rw [← ee] at l
      obtain ⟨_,u,rfl⟩ := unrenameStep _ l
      exact .step u (ih stop rfl)
    | root l v =>
      cases v
      have q := Par.lam l
      rw [← ee] at q
      obtain ⟨y,u,hy⟩ := unrenameStep _ q
      cases y with
      | var | app => contradiction
      | lam b =>
        rw [ren] at hy
        cases hy
        rw [restore] at r
        exact .step u r.lam

def diag (e : Closed) : Closed := lam (app (fresh e) (var none))
def fst : Closed := lam (lam (var (some none)))
def snd : Closed := lam (lam (var none))
theorem choice (e : Closed) (h : Beta (diag e) ident) :
    Red e fst ∨ Red e snd := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  have rig : Rigid ident := rigidLam (rigidSpine none 0)
  rw [rig.eq r] at l
  obtain ⟨b,hb,k⟩ := Shorten.binder l
  unfold ident at hb
  cases hb
  let f : Option (Option Empty) → Option Empty := fun _ => none
  have same : ren f (fresh (fresh e)) = app (fresh e) (var none) := by
    simp only [fresh,ren,renRen]
    have cf : (fun x : Empty => f (some (some x))) = some := by
      funext x; cases x
    rw [cf]
  rw [← same] at k
  obtain ⟨t,g,ht⟩ := unrename _ k
  cases t with
  | lam | app => contradiction
  | var z =>
    have w := peel (peel g (by intro _ _ eq; cases eq)) (by intro _ _ eq; cases eq)
    cases z with
    | none => exact Or.inr w
    | some a =>
      cases a with
      | none => exact Or.inl w
      | some x => cases x
#print axioms choice
end CheckSelector

```
