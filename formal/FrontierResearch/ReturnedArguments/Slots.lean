import FrontierResearch.ReturnedArguments.Last
import FrontierResearch.Slots

/-! Two slot presentations may reach different weak-head endpoints from a
shared start. The two payloads are nevertheless the same at those endpoints. -/
namespace FrontierResearch.ReturnedArguments.Slots
open T WeakHead FrontierResearch.Slots
set_option autoImplicit false
variable {A B : Type} {i j k n : Nat} {s t : Bool}

variable {m p u v z a c d : T A} {b : T A}
local infixl:70 " ·ₗ " => T.app

theorem head (h : Shape a b m) (r : WeakHead.Head m p) : Shape a b p := by
  cases h with
  | raw =>
    cases r with
    | left l =>
      cases l with
      | left k =>
        cases k with
        | left e => cases e
        | root => exact .both _ _ (.raw _ _)
  | both _ _ g =>
    cases r with
    | left l =>
      cases l with
      | left e => cases e
      | root =>
        rw [sub,wrapSub]
        exact .one _ (g.subst (up (plug _)))
  | one _ g =>
    cases r with
    | left e => cases e
    | root =>
      rw [wrapSub]
      apply Shape.layer
      have t := g.subst (plug b)
      rw [cancel] at t
      exact t
  | layer => cases r

theorem path (h : Shape a b m) (r : Path m p) : Shape a b p := by
  induction r with
  | refl => exact h
  | step e _ ih => exact ih (head h e)

theorem align (h : Shape a b u) (k : Shape c d v) (g : Path z u) (f : Path z v) :
    a = c ∧ b = d := by
  rcases HiddenDemand.Slot.compare g f with e | e
  · exact (path h e).det k rfl
  · exact h.det (path k e) rfl

theorem meet (l : Red (enc a b) u) (r : Red (enc c d) v) (g : Path z u) (f : Path z v) :
    ∃ x y, Shape x y u ∧ Shape x y v ∧ Red a x ∧ Red b y ∧ Red c x ∧ Red d y := by
  obtain ⟨_,_,i,j,h⟩ := (Shape.raw _ _).follow l
  obtain ⟨_,_,k,t,s⟩ := (Shape.raw _ _).follow r
  obtain ⟨rfl,rfl⟩ := align h s g f
  exact ⟨_,_,h,s,i,j,k,t⟩


end FrontierResearch.ReturnedArguments.Slots
