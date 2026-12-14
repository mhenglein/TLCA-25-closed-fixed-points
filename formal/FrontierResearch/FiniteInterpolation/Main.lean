import FrontierResearch.FiniteInterpolation.Count
import FrontierResearch.FiniteInterpolation.Reach

/-! A count in the algebra of closed expressions in one varying parameter.
    A closed representative on ordinary inputs is a separate condition. -/
namespace FrontierResearch.FiniteInterpolation.Main
open T Factor Slots SwapLabels Projection Histories Thin Sequence Count
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}

open FrontierResearch.FiniteInterpolation.Trial (FiniteTests Good)

variable {q : Nat → Closed}

def CountAt (C : Closed) (q : Nat → Closed) (n : Nat) :=
  (∀ i j : Fin (n+1), Same q (const (pointAt C i)) (const (pointAt C j)) → i = j) ∧
  ∀ t, Solves q t ↔ ∃ i : Fin (n+1), Same q t (const (pointAt C i))

theorem criterion (r : Realizes n C) :
    FiniteTests C ↔ ∃ q, Stable q ∧ Runs C q ∧ CountAt C q n := by
  constructor
  · intro h
    obtain ⟨q,s,b⟩ := forward h
    exact ⟨q,s,b,separate r q,exhaust r s b⟩
  rintro ⟨_,_,h,_⟩
  exact back h

theorem dichotomy (r : Realizes n C) :
    Barrier.Small (InRange C) ∨ ∃ q, Stable q ∧ Runs C q ∧ CountAt C q n :=
  by
    by_cases b : Barrier.Small (InRange C)
    · exact .inl b
    exact .inr ((criterion r).mp (Reach.cover b))

/-- A ground representative can agree at different times for different inputs. -/
def Represents (q : Nat → Closed) (h : Closed) :=
  ∀ w : Closed, Often fun i => Beta (after (q i) ·ₗ w) (h ·ₗ w)

theorem recovery (a : Runs C q) (b : Represents q h) :
    Retracts C (after h) ∧ ∀ x : Closed, Beta (after (after h) ·ₗ x) (h ·ₗ x) := by
  have e (w : Closed) (i : Nat) (d : Good C (q i) w)
      (v : Beta (after (q i) ·ₗ w) (h ·ₗ w)) :
      Beta (q i ·ₗ w) (after h ·ₗ w) :=
    (involution d.1.1).2.symm.trans
      ((Beta.app .refl ((afterApply _ _).symm.trans v)).trans (afterApply _ _).symm)
  constructor
  · apply limit a
    intro w m
    obtain ⟨k,d⟩ := constant a w
    obtain ⟨i,u,v⟩ := b w (m+k)
    exact ⟨i,by omega,e _ _ (d _ (by omega)) v⟩
  intro w
  obtain ⟨k,d⟩ := constant a w
  obtain ⟨i,u,v⟩ := b w k
  exact (afterApply _ _).trans ((Beta.app .refl (e _ _ (d _ u) v).symm).trans
    ((afterApply _ _).symm.trans v))

theorem exactCount (r : Realizes n C) (a : Runs C q) (b : Represents q h) :
    Exactly (Fixed h) (n+1) := by
  obtain ⟨d,e⟩ := recovery a b
  have m : Fixed h = Fixed (after (after h)) := by
    funext x
    exact propext ⟨fun t => (e x).trans t,fun t => (e x).symm.trans t⟩
  rw [m]
  exact unrestricted r d

theorem representable :
    (∃ q h, Runs C q ∧ Represents q h) ↔ ∃ R, Retracts C R := by
  constructor
  · rintro ⟨_,_,a,b⟩
    exact ⟨_,(recovery a b).1⟩
  rintro ⟨R,d⟩
  refine ⟨fun _ => R,after R,?_,fun _ i => ⟨i,Nat.le_refl i,.refl⟩⟩
  intro t
  exact ⟨0,fun _ _ => ⟨OneContext.Local.full.mpr d _,d.2 _ (involution (d.1 _)).1⟩⟩

end FrontierResearch.FiniteInterpolation.Main
