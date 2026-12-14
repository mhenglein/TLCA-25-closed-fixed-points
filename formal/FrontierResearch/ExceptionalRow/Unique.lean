import FrontierResearch.ExceptionalRow.Count
import FrontierResearch.Canonical

/-! The special case of a unique closed fixed class in every other row. -/
namespace FrontierResearch.ExceptionalRow.Unique
open T RawChange.Ground CongruenceFeedback _root_.FrontierResearch.CongruenceFeedback.Guard Test Filter Count
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Equations (Extend)
variable {J a b : Closed}

def OneAway (F C : Closed) := ∀ t : Closed, ¬ Beta t C → Unique (F ·ₗ t)

def base (F C : Closed) := Stages.Y ·ₗ (F ·ₗ C)

theorem returns (F C : Closed) : Fixed (F ·ₗ C) (base F C) :=
  (Stages.fixedUnroll _).red.sound.symm

theorem weaken (h : OneAway F C) : Off F C (base F C) := by
  intro c x p s
  obtain ⟨w,_,e⟩ := h c p
  have t := (e x s).trans (e _ (returns _ _)).symm
  exact .chain (.base t) (context (generated _) Stages.Y
    (context (generated _) F (.add ⟨rfl,rfl⟩)))

theorem two (h : Good J) (r : OneAway F (key J)) (m : ¬ Unique (F ·ₗ key J)) :
    ∃ a Q, Spectrum.Rows Q a (base F (key J)) := by
  by_cases d : ∀ a, Fixed (F ·ₗ key J) a → Beta a (base F (key J))
  · exact (m ⟨_,returns _ _,d⟩).elim
  obtain ⟨a,e⟩ := Classical.not_forall.mp d
  have f : Fixed (F ·ₗ key J) a := Classical.byContradiction
    (fun z => e (fun p => (z p).elim))
  exact ⟨a,rows h (weaken r) f (returns _ _) (fun u => e (fun _ => u))⟩

theorem conditional :
    ∃ K : Closed, ∀ F, OneAway F K → ¬ Unique (F ·ₗ K) →
      (∃ a Q, Spectrum.Rows Q a (base F K)) ∧ Counts := by
  obtain ⟨J,h⟩ := obtainGood
  refine ⟨key J,fun F r m => ⟨two h r m,?_⟩⟩
  obtain ⟨a,Q,e⟩ := two h r m
  exact fun n => ⟨_,Spectrum.every e n⟩

end FrontierResearch.ExceptionalRow.Unique
