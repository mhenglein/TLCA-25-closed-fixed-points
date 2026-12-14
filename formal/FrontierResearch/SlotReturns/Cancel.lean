import FrontierResearch.SlotReturns.Selector

/-! The feedback test can itself be injective on every closed class. -/
namespace FrontierResearch.SlotReturns.Cancel
open T Factor Projection Slots SwapLabels Reset Selector
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box project)

def record : Closed := lam (lam (box (var (some none)) (var none)))

theorem atPair (X Y : Closed) : Beta (record ·ₗ X ·ₗ Y) (box X Y) := by
  apply Beta.trans (.app .root .refl)
  rw [sub,Injective.subBox,sub,sub]
  apply Beta.trans .root
  rw [Injective.subBox]
  change Beta (box (sub (plug Y) (ren some X)) Y) _
  rw [cancel]
  exact .refl

theorem dataIff (r : Realizes n C) : InRange C (source C X) ↔ Beta X (alpha C) := by
  constructor
  · intro g
    obtain ⟨a,b,h⟩ := rangeIff.mp g
    obtain ⟨e,f⟩ := recover h
    exact f.trans (SwapLabels.reverse r e).symm
  · exact fun b => (onRange C ident ident).transport (encCongr .refl b)

theorem evaluate (C R X : Closed) :
    Beta (feedback C R record ·ₗ X) (side C X (R ·ₗ source C X) (source C X)) :=
  (unfoldAt _ _ _ _).trans (.app .refl (Injective.boxCongr (atPair _ _) (atPair _ _)))

theorem injective (r : Realizes n C) (d : Retracts C R)
    (e : Beta (feedback C R record ·ₗ X) (feedback C R record ·ₗ Y)) : Beta X Y := by
  have h := (evaluate _ _ _).symm.trans (e.trans (evaluate _ _ _))
  by_cases p : Beta (R ·ₗ source C X) (source C X)
  · have l := (dataIff r).mp ((d.1 _).transport p.symm)
    by_cases q : Beta (R ·ₗ source C Y) (source C Y)
    · exact l.trans ((dataIff r).mp ((d.1 _).transport q.symm)).symm
    rcases Reset.reflect r h.symm (fun z => q (project z).2) with u|u <;>
      exact (project u.1).1.symm
  rcases Reset.reflect r h (fun z => p (project z).2) with u|u <;>
    exact (project u.1).1

end FrontierResearch.SlotReturns.Cancel
