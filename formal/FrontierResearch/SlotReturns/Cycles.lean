import FrontierResearch.SlotReturns.Branches
import FrontierResearch.SlotReturns.Scatter

/-! Allow different parameters at successive steps of a nonempty cycle. -/
namespace FrontierResearch.SlotReturns.Cycles
open T Factor Projection Slots SwapLabels Program Perturb Fiber Selector Reset Branches
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {l : List Closed}

def walk (C R : Closed) : List Closed → Closed → Closed
  | [], X => X
  | H :: l, X => feedback C R H ·ₗ walk C R l X

theorem factor (r : Realizes n C) (d : Retracts C R) (H X : Closed) (l : List Closed) :
    ∃ f g, Maps f ∧ Maps g ∧ (∀ Y, InRange C Y → Beta (f Y) (g Y)) ∧
      Beta (walk C R l (feedback C R H ·ₗ X)) (label C (g (source C X)) (f (source C X))) := by
  induction l with
  | nil =>
    exact ⟨fun Y => H ·ₗ X ·ₗ Y,fun Y => H ·ₗ X ·ₗ (R ·ₗ Y),
      fun _ v => Program.apply (lit _) v,
      fun _ v => Program.apply (lit _) (Program.apply (lit _) v),
      fun _ v => .app .refl (d.2 _ v).symm,unfoldAt _ _ _ _⟩
  | cons K l ih =>
    obtain ⟨f,g,a,b,p,e⟩ := ih
    let h := fun Y => label C (g Y) (f Y)
    have k : Maps h := fun _ v => tag C (b _ v) (a _ v)
    let z := fun Y => source C (h Y)
    have t : Maps z := sourceMap C k
    have m (Y) (v : InRange C Y) : InRange C (z Y) :=
      (Cancel.dataIff r).mpr (Reset.same r (p _ v).symm .refl)
    exact ⟨fun Y => K ·ₗ h Y ·ₗ z Y,fun Y => K ·ₗ h Y ·ₗ (R ·ₗ z Y),
      fun _ v => Program.apply (Program.apply (lit _) (k _ v)) (t _ v),
      fun _ v => Program.apply (Program.apply (lit _) (k _ v))
        (Program.apply (lit _) (t _ v)),
      fun _ v => .app .refl (d.2 _ (m _ v)).symm,
      (Beta.app .refl e).trans (unfoldAt _ _ _ _)⟩

theorem closedIff (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (s : Quiet C (source C X)) :
    Beta (walk C R l (feedback C R H ·ₗ X)) X ↔ Beta X (alpha C) := by
  constructor
  · intro v
    obtain ⟨f,g,a,b,p,e⟩ := factor r d H X l
    exact selector r d u s a b p (e.symm.trans v)
  · intro e
    induction l with
    | nil => exact whenAlpha r d e
    | cons K l ih => exact (Beta.app .refl ih).trans (whenAlpha r d e)

theorem anyCycle (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (e : Beta (walk C R l (feedback C R H ·ₗ X)) X) (b : ¬ Beta X (alpha C))
    {v : Nat → Nat → Closed} (k : ∀ j, ZeroReturn.Sequence.Universal (v j)) :
    ∃ q, FiniteInterpolation.Thin.Stable q ∧ Genuine.Actual C q ∧
      Scatter.Lost q (source C X) ∧ Scatter.AllLate q v :=
  Scatter.scatter k ⟨_,_,.refl⟩ (fun s => b ((closedIff r d u s).mp e))

end FrontierResearch.SlotReturns.Cycles
