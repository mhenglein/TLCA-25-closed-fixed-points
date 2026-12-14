import FrontierResearch.FiniteInterpolation.Trial

/-! A failed finite tuple gives a common enumerable bound for all returns. -/
namespace FrontierResearch.FiniteInterpolation.Reach
open T Factor Slots SwapLabels Projection Histories RepresentedActions.Trial RepresentedActions.Barrier
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}

open ZeroReturn.Probes (compose comp)
open FrontierResearch.FiniteInterpolation.Trial (FiniteTests image)

theorem ignore (C w y : Closed) :
    Beta (compose K (P C) ·ₗ w ·ₗ y) (P C ·ₗ w) :=
  (Beta.app (comp _ _ _) .refl).trans ((Beta.app Beta.root .refl).trans (constApply _ _))

theorem fails (m : ¬ FiniteTests C) : Small (InRange C) := by
  obtain ⟨l,v⟩ := Classical.not_forall.mp m
  have c : ClosedUnder (InRange C) := fun {_ _} e a => a.transport e.symm
  have s : Sends (InRange C) (compose K (P C)) l :=
    fun w _ y _ => ⟨w,ignore C w y⟩
  have a : Fail (InRange C) (compose K (P C)) l ident id := by
    intro h d
    apply v
    refine ⟨h,?_⟩
    intro w i
    obtain ⟨z,b⟩ := d w i
    have e := ignore C w (h ·ₗ w)
    exact ⟨z,(Beta.app .refl ((identFixed _).trans e).symm).trans (b.trans e)⟩
  exact shrink c (image C) s a (identity _) l (fun _ i k => (k i).elim)

theorem cover (n : ¬ Small (InRange C)) : FiniteTests C :=
  Classical.byContradiction fun m => n (fails m)

end FrontierResearch.FiniteInterpolation.Reach
