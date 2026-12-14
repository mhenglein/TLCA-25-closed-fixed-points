import FrontierResearch.ExceptionalRow.Gate

/-! Exhaust the closed solutions after testing an arbitrary searchable property of a row. -/
namespace FrontierResearch.ExceptionalRow.Filter
open T RawChange.Ground CongruenceFeedback _root_.FrontierResearch.CongruenceFeedback.Guard RepresentedActions TestPair Test Gate
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Equations (Extend)
open ReverseEdge.Descent (propagate)
variable {a b J B : Closed} {P : Check}

def Off (F C B : Closed) :=
  ∀ c x : Closed, ¬ Beta c C → Fixed (F ·ₗ c) x → Extend c C x B

theorem force (h : Good J) (r : Off F (key J) B)
    (w : Beta (gate J a b Y B) (key J))
    (s : Fixed (F ·ₗ gate J a b Y X) X) : Beta (gate J a b Y X) (key J) := by
  by_cases p : Beta (gate J a b Y X) (key J)
  · exact p
  have d := guarded J a b Y X B
  have g := Gen.chain d (Gen.base w)
  have e := h.1 X B (propagate g (generated _) (r _ _ p s))
  exact (lift betaTheory e d).trans w

theorem filter (h : Good J) (r : Off F (key J) B)
    (p : Find P) (s : Stable P) (w : ∀ y, P y B) :
    ∃ Q : Closed, ∀ y x, Fixed (Q ·ₗ y) x ↔ P y x ∧ Fixed (F ·ₗ key J) x := by
  obtain ⟨a,b,d⟩ := equation p s
  obtain ⟨Q,e⟩ := compile J a b F
  have t (y x : Closed) : Beta (gate J a b y x) (key J) ↔ P y x :=
    (h.2 _ _).trans (d y x).symm
  refine ⟨Q,fun y x => ?_⟩
  constructor
  · intro m
    have n : Fixed (F ·ₗ gate J a b y x) x := (e y x).symm.trans m
    have u := force h r ((t y B).mpr (w y)) n
    exact ⟨(t _ _).mp u,(Spectrum.fixedCongr (.app .refl u) .refl).mp n⟩
  · rintro ⟨u,v⟩
    exact (e y x).trans ((Beta.app (.app .refl ((t y x).mpr u)) .refl).trans v)

end FrontierResearch.ExceptionalRow.Filter
