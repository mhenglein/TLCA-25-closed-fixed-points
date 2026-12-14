import FrontierResearch.SlotEvaluation.Forecast
import FrontierResearch.Order

/-! A predictor extends on slots to a genuine counted operator.
It also extends there to an operator with infinitely many fixed classes. -/
namespace FrontierResearch.SlotEvaluation.Completion
open T Factor Projection Slots SwapLabels Route Action Forecast
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open ZeroReturn.Sequence (Universal)
open ZeroReturn.Probes (probe)
variable {w : Nat → Closed} {s : Nat → Nat}

def SameSlots (H F : Closed) := ∀ X, Slot X → Beta (H ·ₗ X) (F ·ₗ X)

theorem acts (k : Universal w) (b : Predicts C H w) :
    (∀ X, Slot X → InRange C (H ·ₗ X)) ∧
    ∀ X, InRange C X → Beta (H ·ₗ X) (L ·ₗ X) := by
  constructor
  · rintro X ⟨x,y,e⟩
    obtain ⟨Q,m,_,v⟩ := Forecast.all k b (onRange C x y) x y
    exact (involution m).1.transport ((Beta.app .refl e).trans v.symm)
  intro X m
  obtain ⟨x,y,e⟩ := rangeIff.mp m
  obtain ⟨Q,_,f,v⟩ := Forecast.all k b m (label C x y) (label C y x)
  exact (Beta.app .refl e).trans (v.symm.trans (.app .refl ((Beta.app .refl e.symm).trans f)))

theorem complete (r : Realizes n C) (k : Universal w) (b : Predicts C H w) :
    ∃ R, Retracts C R ∧ SameSlots H (after R) ∧ Exactly (Fixed (after R)) (n+1) := by
  obtain ⟨d,g⟩ := acts k b
  obtain ⟨z,m⟩ := Return.outside r
  obtain ⟨U,V,a⟩ := Return.split m (d _ ⟨z,z,.refl⟩)
  let R := compose H (total U V)
  have e (X : Closed) (v : Slot X) : Beta (R ·ₗ X) (L ·ₗ (H ·ₗ X)) := by
    obtain ⟨x,y,o⟩ := v
    have f : Beta (total U V ·ₗ X) (H ·ₗ X) :=
      (Beta.app .refl o).trans ((compute _ _ _).trans ((a x y).symm.trans (.app .refl o.symm)))
    exact (comp _ _ _).trans ((Beta.app .refl f).trans (g _ (d _ ⟨x,y,o⟩)))
  have t : Retracts C R := by
    refine ⟨fun X => Return.range (d _ ⟨_,_,.refl⟩),?_⟩
    intro X h
    obtain ⟨_,_,o⟩ := rangeIff.mp h
    exact (e _ ⟨_,_,o⟩).trans ((Beta.app .refl (g X h)).trans (involution h).2)
  refine ⟨R,t,?_,unrestricted r t⟩
  intro X v
  exact ((afterApply _ _).trans ((Beta.app .refl (e X v)).trans (involution (d X v)).2)).symm

/-- An arbitrary slot observer can be made to fix every fixed point of K. -/
def broad (H : Closed) := lam (var none ·ₗ ren some (compose H L))

theorem applyBroad (H X : Closed) :
    Beta (broad H ·ₗ X) (X ·ₗ compose H L) := by
  apply Beta.trans .root
  rw [sub,cancel]; exact .refl

theorem broadSame (H : Closed) : SameSlots H (broad H) := by
  rintro X ⟨x,y,e⟩
  apply Beta.symm
  exact (applyBroad _ _).trans ((Beta.app e .refl).trans ((Replace.push _ _ _).sound.trans
    ((comp _ _ _).trans (.app .refl ((swap _ _).trans e.symm)))))

theorem broadInfinite (H : Closed) : Infinite (broad H) := by
  obtain ⟨x,h,e⟩ := Order.controls.2.1
  refine ⟨x,?_,e⟩
  intro i
  have u (a d : Closed) : Beta (K ·ₗ a ·ₗ d) a :=
    (Beta.app Beta.root .refl).trans (constApply _ _)
  exact (applyBroad _ _).trans ((Beta.app (h i).symm .refl).trans (u _ _))

theorem samePrediction (a : Agrees q w s H) : Agrees q w s (broad H) := by
  intro N
  obtain ⟨i,v,e⟩ := a N
  exact ⟨i,v,e.trans (broadSame _ _ ⟨_,_,.refl⟩)⟩

end FrontierResearch.SlotEvaluation.Completion
