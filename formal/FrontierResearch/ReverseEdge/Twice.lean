import FrontierResearch.ReverseEdge.Reports

/-! For the original children, every second step is strict at a quiet grandchild. -/
namespace FrontierResearch.ReverseEdge.Twice
open T Factor RawChange.Ground Slots Projection SwapLabels SlotReturns Selector Reset Fiber Perturb Signed Descent Branches
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Equations (Extend)
variable {g : Rel}

theorem parent (k : Theory g) (r : Realizes n C) (h : g X (R ·ₗ X)) :
    g (node C R i X) (anchor C) :=
  slots k (hold k _) (entry k r (boxEq k (hold k _) h))

theorem step (k : Theory g) (r : Realizes n C) (d : Retracts C R) (h : g X (R ·ₗ X)) :
    g (node C R i X) (R ·ₗ node C R i X) :=
  reset k r d (boxEq k (hold k _) h)

theorem lift (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (h : Extend Y (R ·ₗ Y) X (R ·ₗ X)) (i : Nat) :
    Reports C Y (node C R i X) (R ·ₗ node C R i X) := by
  let k := generated (RawChange.Single.Equation Y (R ·ₗ Y))
  have f := k.chain (k.flip (parent (i := i) k r h)) (step (i := i) k r d h)
  have j := k.chain (marked (t := witness i) k r h)
    (k.chain (k.base (exchange (C := C) (a := ident) (b := ident) .refl).symm) (context k L f))
  exact Reports.assemble d u (onRange _ _ _) (onRange _ _ _) (d.1 _) f j .refl .refl .refl

theorem strict (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (p : ¬ InRange C X) (s : Quiet C (node C R j (node C R i X))) :
    let Z := node C R j (node C R i X)
    Below Z (R ·ₗ Z) X (R ·ₗ X) := by
  have a := outside (i := i) r d p
  have v := outside (i := j) r d a
  exact ⟨fun e => v ((d.1 _).transport e),
    step (generated _) r d (step (generated _) r d (.add ⟨rfl,rfl⟩)),
    fun e => a (Reports.forbids r d u s (lift r d u e i))⟩

end FrontierResearch.ReverseEdge.Twice
