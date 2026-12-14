import FrontierResearch.FiniteSections.Reach
import FrontierResearch.DeedBox.Missed

/-! A two-point observation of raw labels factors on those points
through an observation of data. Splitting needs only one extra test. -/
namespace FrontierResearch.FiniteSections.Labels
open T Factor Projection Slots SwapLabels FiniteInterpolation DeedBox.Missed Reach
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Trial (FiniteTests)
open Cycles (fit)

theorem extract (a : Realizes n C) (c : FiniteTests C) (u v x y : Closed) :
    ∃ M, Beta (M ·ₗ out C u v) (label C u v) ∧ Beta (M ·ₗ out C x y) (label C x y) := by
  have h : ∀ z ∈ [out C u v,out C x y], InRange C z := by
    intro z m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact onRange ..
  obtain ⟨Q,r,t⟩ := fit a c _ h [omegaTerm] []
  obtain ⟨_,_,e⟩ := rangeIff.mp (r omegaTerm (by simp)).1
  obtain ⟨M,N,g⟩ := Slots.uniform e
  refine ⟨M,?_,?_⟩
  · exact (Slots.recover ((g _).symm.trans (t.1 _ List.mem_cons_self).1)).1
  · exact (Slots.recover ((g _).symm.trans (t.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1)).1

theorem measured (a : Realizes n C) (c : FiniteTests C)
    (e : ¬ Beta (H ·ₗ label C u v) (H ·ₗ label C x y))
    (b : Beta (H ·ₗ label C u v) W) : Large W := by
  obtain ⟨M,l,r⟩ := extract a c u v x y
  have p := (applyPost H M (out C u v)).trans (.app .refl l)
  have q := (applyPost H M (out C x y)).trans (.app .refl r)
  exact strict a c (onRange C u v) (onRange C x y) (H := post H M)
    (fun z => e (p.symm.trans (z.trans q))) (p.trans b)

theorem separates (a : Realizes n C) :
    ¬ Beta (label C (witness 0) (witness 0)) (label C (witness 0) (witness 1)) := by
  intro e
  rcases (a _ _ _ _).mp e with t|t|⟨i,p,_⟩
  · exact witnessNe (by decide) t.2
  · exact witnessNe (by decide) t.2
  rcases p with l|r
  · exact witnessNe (by omega) l.2
  · exact witnessNe (by omega) r.1

theorem every (a : Realizes n C) (c : FiniteTests C)
    (b : Beta (label C u v) W) : Large W := by
  have aux (x y : Closed) (e : ¬ Beta (label C u v) (label C x y)) : Large W :=
    measured a c (H := ident) (u := u) (v := v) (x := x) (y := y)
      (fun z => e ((identFixed _).symm.trans (z.trans (identFixed _)))) ((identFixed _).trans b)
  by_cases h : Beta (label C u v) (label C (witness 0) (witness 0))
  · exact aux _ _ (fun t => separates a (h.symm.trans t))
  exact aux _ _ h

end FrontierResearch.FiniteSections.Labels
