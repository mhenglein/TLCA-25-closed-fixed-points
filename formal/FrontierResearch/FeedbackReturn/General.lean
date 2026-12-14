import FrontierResearch.FeedbackReturn.Stack
import FrontierResearch.CycleInputs

/-! Consequences of eventual entry without any classifier implementation.
    The failure of reversal need only be checked after additional steps. -/
namespace FrontierResearch.FeedbackReturn.General
open T Factor Slots Projection SwapLabels
local infixl:70 " ·ₗ " => T.app

open Injective (it itCongr itSub itAdd times)
open CycleInputs (testInput Guard)
variable {n m : Nat} {C H X Z : Closed}

def Acts (C H : Closed) (b : Bool) :=
  ∀ X, InRange C X → Beta (H ·ₗ X) (CycleInputs.turn b X)
def Reaches (C H : Closed) :=
  ∀ X, ∃ k, InRange C (it H k X)

def power (H : Closed) (i : Nat) : Closed :=
  lam (it (ren some H) i (var none))

theorem powerApply (H X : Closed) (i : Nat) :
    Beta (power H i ·ₗ X) (it H i X) := by
  apply Beta.trans Beta.root
  rw [itSub,cancel]; exact .refl

variable {b : Bool}

theorem Acts.stays (a : Acts C H b) (w : InRange C X) : InRange C (H ·ₗ X) := by
  apply InRange.transport _ (a X w)
  cases b
  · exact w
  exact (involution w).1

theorem Acts.even (a : Acts C H b) (w : InRange C X) (i : Nat) :
    Beta (it H (2*i) X) X := by
  apply times
  have p := a _ (a.stays w)
  have q := a X w
  cases b
  · exact p.trans q
  · exact p.trans ((Beta.app .refl q).trans (involution w).2)

theorem Acts.fixedAnchor (a : Acts C H b) (r : Realizes n C) (i : Fin (n+1)) :
    Fixed H (pointAt C i) := by
  obtain ⟨w,f⟩ := (restrictedIff r _).mpr ⟨i,.refl⟩
  have t := a _ w
  cases b
  · exact t
  exact t.trans f

theorem advanceRange (a : Acts C H b) {k : Nat} (e : InRange C (it H k X)) (d : k ≤ m) :
    InRange C (it H m X) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le d
  rw [itAdd]
  clear d
  induction j with
  | zero => exact e
  | succ _ h => exact a.stays h

theorem bound (a : Acts C H b) (e : ∀ X, InRange C (it H m X)) :
    Retracts C (power H (2*m)) := by
  constructor
  · exact fun X => (advanceRange a (e X) (show m ≤ 2*m by omega)).transport (powerApply _ _ _)
  exact fun X w => (powerApply _ _ _).trans (a.even w m)

theorem criterion (r : Realizes n C) :
    (∃ H b m, Acts C H b ∧ ∀ X, InRange C (it H m X)) ↔ ∃ U V, Laws C U V := by
  constructor
  · rintro ⟨_,_,_,a,e⟩
    exact necessary (bound a e)
  · rintro ⟨_,_,u⟩
    have a := sufficient r u
    exact ⟨_,false,1,a.2,a.1⟩

theorem counts (r : Realizes n C) (a : Acts C H true) (e : Reaches C H) :
    Exactly (Fixed H) (n+1) := by
  refine ⟨_,pointAtDistinct r,fun X => ?_⟩
  rw [← restrictedIff r X]
  constructor
  · intro f
    obtain ⟨k,t⟩ := e X
    have u := times (m := 1) f k
    rw [Nat.one_mul] at u
    have w := t.transport u.symm
    exact ⟨w,(a _ w).symm.trans f⟩
  · rintro ⟨w,t⟩
    exact (a _ w).trans t

theorem noCollapse (r : Realizes n C) (p : 0 < n) (g : Guard n C Z)
    (a : Acts C H b) (i k : Nat) (e : InRange C (it H k (testInput C Z i))) :
    ∀ G d, Acts C G d → ¬ Beta (G ·ₗ it H k (testInput C Z i))
      (G ·ₗ (L ·ₗ it H k (testInput C Z i))) := by
  have t (j : Nat) : CycleInputs.Spans n C Z i (it H j (testInput C Z i)) := by
    induction j with
    | zero => exact (CycleInputs.originals r p Z i).1
    | succ _ h =>
      obtain ⟨u,v,l,x,y⟩ := h
      exact ⟨u,v,l,CycleInputs.send x (a.fixedAnchor r u),CycleInputs.send y (a.fixedAnchor r v)⟩
  have c := (CycleInputs.cycle r g (t k) e).1
  intro G d h eq
  have v := (h _ e).symm.trans (eq.trans (h _ (involution e).1))
  cases d
  · exact c v.symm
  exact c (v.trans (involution e).2)

theorem persistent (r : Realizes n C) (p : 0 < n) :
    ∃ Z, ∀ H b, Acts C H b → Reaches C H → ∀ i, ∃ m, ∀ k, m ≤ k →
      ∀ G d, Acts C G d →
        ¬ Beta (G ·ₗ it H k (L ·ₗ testInput C Z i)) (G ·ₗ (L ·ₗ it H k (testInput C Z i))) := by
  obtain ⟨Z,g⟩ := CycleInputs.guard r
  refine ⟨Z,fun H b a e i => ?_⟩
  obtain ⟨m,w⟩ := e (testInput C Z i)
  refine ⟨m,fun k l G d h eq => noCollapse r p g a i k (advanceRange a w l) G d h ?_⟩
  exact (Beta.app .refl (itCongr .refl _ (CycleInputs.inputFixed _ _ _).symm)).trans eq

end FrontierResearch.FeedbackReturn.General
