import FrontierResearch.OrdinaryInterpolation.Prefix

/-! Arbitrary countable tables of ordinary data on one fixed list of inputs.
    The stage is allowed to depend on the position and on the test program. -/
namespace FrontierResearch.OrdinaryInterpolation.Table
open T Factor Slots SwapLabels Projection Histories FiniteInterpolation Copy Prefix FiniteInterpolation.Trial Thin Sequence ZeroReturn.Sequence
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}

open EquationStreams (coord fill reads)
open StreamGap (select selectRun)

variable {E : Closed} {d : Nat → Closed}

def Writes (E : Closed) (q d : Nat → Closed) :=
  ∀ j, Late fun i => Beta (q i ·ₗ (E ·ₗ get j)) (d j)

theorem raw (z : FiniteTests C) (p : Works E) (d : Nat → Closed) :
    ∃ q, Stable q ∧ Runs C q ∧ Writes E q (fun j => P C ·ₗ d j) := by
  let ok := fun i => Trial.self (searchable C E d (i+1)) closedUnder
    (prescribe z p d (i+1)) ((List.range (i+1)).map prog)
  let f := fun i => Classical.choose (ok i)
  obtain ⟨s,h,g⟩ := settle f
  refine ⟨_,g,?_,?_⟩
  · intro t
    obtain ⟨k,e⟩ := FiniteInterpolation.Sequence.listed t
    refine ⟨k,?_⟩
    intro i r
    have b : prog k ∈ (List.range (s i+1)).map prog :=
      List.mem_map.mpr ⟨k,List.mem_range.mpr (by have := h i; omega),rfl⟩
    exact Trial.transport .refl (.app e .refl) ((Classical.choose_spec (ok _)).2 _ b)
  intro j
  exact ⟨j,fun i r => (Classical.choose_spec (ok (s i))).1 j (by have := h i; omega)⟩

theorem data (z : FiniteTests C) (p : Works E) (b : ∀ j, InRange C (d j)) :
    ∃ q, Stable q ∧ Runs C q ∧ Writes E q d := by
  let v := fun j => Classical.choose (b j)
  obtain ⟨q,s,r,t⟩ := raw z p v
  refine ⟨q,s,r,?_⟩
  intro j
  obtain ⟨k,h⟩ := t j
  exact ⟨k,fun i e => (h i e).trans (Classical.choose_spec (b j)).symm⟩

theorem reverse {q : Nat → Closed} (a : Writes E q d) (b : ∀ j, Fixed L (d j)) :
    Writes E (fun i => after (q i)) d := by
  intro j
  obtain ⟨k,h⟩ := a j
  exact ⟨k,fun i e => (afterApply _ _).trans ((Beta.app .refl (h i e)).trans (b j))⟩

theorem agrees {q : Nat → Closed} (r : FiniteInterpolation.Main.Represents q h)
    (a : Writes E (fun i => after (q i)) d) (j : Nat) :
    Beta (h ·ₗ (E ·ₗ get j)) (d j) := by
  obtain ⟨k,w⟩ := a j
  obtain ⟨i,b,u⟩ := r (E ·ₗ get j) k
  exact u.symm.trans (w _ b)
theorem fullPrefix (a : Retracts C h) (p : Works E)
    (b : ∀ j, InRange C (d j)) (n : Nat) :
    ∃ Q, Retracts C Q ∧ ∀ j < n, Beta (Q ·ₗ (E ·ₗ get j)) (d j) := by
  let s := fill ident n d
  obtain ⟨Q,e,u⟩ := Prefix.extend a p (select s)
  refine ⟨Q,e,?_⟩
  intro j r
  have v : Beta (select s ·ₗ get j) (d j) :=
    (selectRun _ _).trans ((lookup j s).trans (reads _ _ r))
  exact (u _ ((b j).transport v)).trans v

theorem full (a : Retracts C h) (p : Works E) (b : ∀ j, InRange C (d j)) :
    ∃ q, Stable q ∧ Runs C q ∧ Writes E q d ∧ ∀ i, Retracts C (q i) := by
  let ok := fun n => fullPrefix a p b (n+1)
  let f := fun i => Classical.choose (ok i)
  obtain ⟨s,h,g⟩ := settle f
  have m (i : Nat) : Retracts C (f (s i)) := (Classical.choose_spec (ok _)).1
  refine ⟨_,g,?_,?_,m⟩
  · intro t
    exact ⟨0,fun i _ => ⟨OneContext.Local.full.mpr (m i) _,
      (m i).2 _ (involution ((m i).1 _)).1⟩⟩
  intro j
  exact ⟨j,fun i r => (Classical.choose_spec (ok (s i))).2 j (by have := h i; omega)⟩

theorem choose (z : FiniteTests C) (p : Works E) (b : ∀ j, InRange C (d j)) :
    ∃ q, Stable q ∧ Runs C q ∧ Writes E q d ∧
      ((∃ R, Retracts C R) → ∀ i, Retracts C (q i)) := by
  by_cases u : ∃ R, Retracts C R
  · obtain ⟨R,a⟩ := u
    obtain ⟨q,s,r,t,v⟩ := full a p b
    exact ⟨q,s,r,t,fun _ => v⟩
  obtain ⟨q,s,r,t⟩ := data z p b
  exact ⟨q,s,r,t,fun h => (u h).elim⟩

end FrontierResearch.OrdinaryInterpolation.Table
