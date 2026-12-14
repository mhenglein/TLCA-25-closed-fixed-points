import FrontierResearch.ReverseEdge.Sparse
import FrontierResearch.SlotReturns.Branches

/-! No reverse via mixed labels or an arbitrary chain of the admitted equations. -/
namespace FrontierResearch.ReverseEdge.Exclusion
open T Factor RawChange.Ground Slots Projection SwapLabels SlotReturns Selector Reset ZeroReturn.Probes ZeroReturn.Sequence FiniteInterpolation.Thin
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open _root_.FrontierResearch.ReverseEdge.Links (Written Common Edge Gamma)
open FiniteInterpolation.Trial (FiniteTests)
open Injective (Periodic)
variable {w : Nat → Closed} {ts : List Closed} {a b : Closed}

theorem tests (d : Retracts C R) : FiniteTests C :=
  fun _ => ⟨R, fun x _ => ⟨d.1 x,d.2 _ ⟨_,.refl⟩⟩⟩

def Attached (ts : List Closed) (C X : Closed) := Gamma ts X (anchor C)

theorem touched (r : Realizes n C) (h : FiniteTests C) (v : InRange C X) :
    Attached ts C X := Answers.collapse r h v (onRange _ _ _) ts

theorem node (r : Realizes n C) (h : FiniteTests C) (R X : Closed) (i : Nat) :
    Attached ts C (Branches.node C R i X) :=
  Answers.mixed r h _ _ _ _ (onRange _ _ _) ts

theorem back (r : Realizes n C) (h : FiniteTests C) (s : Attached ts C Y)
    (t : Attached ts C Z) (m : InRange C W) (e : Equations.Extend Y Z X W) :
    Attached ts C X := by
  have p : Gamma ts X W := by
    refine least (Links.theory _) ?_ e
    rintro _ _ ⟨rfl,rfl⟩
    exact .chain s (.flip t)
  exact .chain p (touched r h m)

theorem main (r : Realizes n C) (h : FiniteTests C) (s : Attached ts C Y)
    (t : Attached ts C Z) (e : Gamma ts (H ·ₗ Y) X) (m : InRange C (H ·ₗ Z)) :
    Attached ts C X :=
  .chain (.flip e) (.chain (context (Links.theory _) H (.chain s (.flip t))) (touched r h m))

theorem escapes (a : Universal w) (C : Closed) :
    Late fun i => ¬ Attached [] C (probe (w i)) := Escape.avoids a [] (anchor C)

theorem onlyOne (v : Sparse.Unique w) (p : Attached ts C (probe (w i))) (q : Attached ts C (probe (w j))) :
    i = j := v _ _ (.inl (Links.lower (List.nil_subset _) (.chain p (.flip q))))

theorem loses (d : ¬ Attached [] C X) (r : Realizes n C) (v : Retracts C R)
    (i : Nat) : ¬ Equations.Extend (Branches.node C R i X) (R ·ₗ Branches.node C R i X)
      X (R ·ₗ X) :=
  fun h => d (back r (tests v) (node r (tests v) _ _ _) (touched r (tests v) (v.1 _)) (v.1 _) h)

theorem onePeriodic (v : Sparse.Unique w) (h : ¬ Infinite F) (p : Periodic F X) (q : Periodic F Y)
    (a : Gamma [] (H ·ₗ X) (probe (w i))) (b : Gamma [] (H ·ₗ Y) (probe (w j))) :
    i = j :=
  v _ _ (.inl (.chain (.flip a) (.chain (context (Links.theory _) H (Links.finite h p q [])) b)))

end FrontierResearch.ReverseEdge.Exclusion
