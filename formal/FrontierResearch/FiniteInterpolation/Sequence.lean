import FrontierResearch.FiniteInterpolation.Thin

/-! One sequence of tests for every closed expression in the proposed map. -/
namespace FrontierResearch.FiniteInterpolation.Sequence
open T Factor Slots SwapLabels Projection Histories ZeroReturn.Sequence Thin
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}

open FrontierResearch.FiniteInterpolation.Trial

def Runs (C : Closed) (q : Nat → Closed) :=
  ∀ t : Closed, Late fun i => Good C (q i) (t ·ₗ q i)

theorem listed (t : Closed) : ∃ i, Beta (prog i) t := by
  obtain ⟨d,e⟩ := Interpret.covers t
  obtain ⟨i,u⟩ := listing.covers d
  exact ⟨i,by unfold prog; rw [u]; exact e⟩

theorem forward (a : FiniteTests C) : ∃ q, Stable q ∧ Runs C q := by
  let possible := fun n => simultaneous a ((List.range (n+1)).map prog)
  let p := fun i => Classical.choose (possible i)
  obtain ⟨s,h,g⟩ := settle p
  refine ⟨_,g,?_⟩
  intro t
  obtain ⟨k,e⟩ := listed t
  refine ⟨k,?_⟩
  intro i d
  have b : prog k ∈ (List.range (s i+1)).map prog :=
    List.mem_map.mpr ⟨k,List.mem_range.mpr (by have := h i; omega),rfl⟩
  exact transport .refl (.app e .refl) (Classical.choose_spec (possible _) _ b)

variable {q : Nat → Closed}

theorem constant (a : Runs C q) (w : Closed) : Late fun i => Good C (q i) w := by
  obtain ⟨k,h⟩ := a (const w)
  exact ⟨k,fun i e => transport .refl (constApply _ _) (h i e)⟩

theorem back (a : Runs C q) : FiniteTests C := by
  intro l
  obtain ⟨k,h⟩ := Thin.finite (T := fun w i => Good C (q i) w) l
    (fun w _ => constant a w)
  exact ⟨q k,fun w b => (h k (Nat.le_refl k) _ b).1⟩

theorem limit (a : Runs C q) (h : Closed)
    (b : ∀ w : Closed, Often (fun i => Beta (q i ·ₗ w) (h ·ₗ w))) :
    Retracts C h := by
  apply OneContext.Local.full.mp
  intro w
  obtain ⟨k,m⟩ := constant a w
  obtain ⟨i,u,e⟩ := b w k
  obtain ⟨j,v,d⟩ := b (P C ·ₗ w) k
  exact ⟨(m i u).1.1.transport e.symm,d.symm.trans (m j v).1.2⟩

theorem leaves (a : Runs C q) (m : ¬ ∃ h, Retracts C h) (h : Closed) :
    ∃ w, Late fun i => ¬ Beta (q i ·ₗ w) (h ·ₗ w) := by
  apply Classical.byContradiction
  intro v
  apply m
  refine ⟨h,limit a h ?_⟩
  intro w k
  apply Classical.byContradiction
  intro b
  exact v ⟨w,k,fun i t e => b ⟨i,t,e⟩⟩

end FrontierResearch.FiniteInterpolation.Sequence
