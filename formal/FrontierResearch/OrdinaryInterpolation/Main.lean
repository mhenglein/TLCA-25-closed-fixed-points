import FrontierResearch.OrdinaryInterpolation.Diagonal

/-! Failure of representation can be forced even with a full retraction at
    each stage, provided one such retraction exists. No existence is assumed silently. -/
namespace FrontierResearch.OrdinaryInterpolation.Main
open T Factor Slots SwapLabels Projection Histories FiniteInterpolation Copy Prefix Table Thin Sequence Count
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}

open FiniteInterpolation.Trial (FiniteTests)
open FiniteInterpolation.Main (CountAt Represents)
open Diagonal (Separate Avoids targets rejected)

variable {E : Closed} {q d : Nat → Closed}

theorem prescribe (r : Realizes n C) (z : FiniteTests C) (p : Works E)
    (b : ∀ j, InRange C (d j)) :
    ∃ q, Stable q ∧ Runs C q ∧ CountAt C q n ∧ Writes E (fun i => after (q i)) d ∧
      ((∃ R, Retracts C R) → ∀ i, Retracts C (q i)) := by
  obtain ⟨q,s,u,t,v⟩ := Table.choose z p (d := fun j => L ·ₗ d j)
    (fun j => (involution (b j)).1)
  refine ⟨q,s,u,⟨separate r q,exhaust r s u⟩,?_,v⟩
  intro j
  obtain ⟨k,h⟩ := t j
  exact ⟨k,fun i w => (afterApply _ _).trans
    ((Beta.app .refl (h i w)).trans (involution (b j)).2)⟩

theorem badRun (r : Realizes n C) (p : Works E) :
    FiniteTests C ↔ ∃ q d, Stable q ∧ Runs C q ∧ CountAt C q n ∧
      Writes E (fun i => after (q i)) d ∧ Separate d ∧ Avoids E d ∧
      (∀ h, ¬ Represents q h) ∧
      ((∃ R, Retracts C R) → ∀ i, Retracts C (q i)) := by
  constructor
  · intro z
    obtain ⟨d,b,g,e⟩ := targets r E
    obtain ⟨q,s,u,c,t,v⟩ := prescribe r z p b
    exact ⟨q,d,s,u,c,t,g,e,rejected e t,v⟩
  rintro ⟨_,_,_,u,_⟩
  exact back u

theorem bothRuns (r : Realizes n C) (a : Retracts C h) :
    ∃ q, Stable q ∧ Runs C q ∧ CountAt C q n ∧ (∀ g, ¬ Represents q g) ∧
      (∀ i, Retracts C (q i) ∧ Exactly (Fixed (after (q i))) (n+1)) ∧
      (∃ q' g, Runs C q' ∧ Represents q' g) := by
  obtain ⟨_,p⟩ := universal
  have z : FiniteTests C := fun l => ⟨h,fun t _ => OneContext.Local.full.mpr a t⟩
  obtain ⟨q,_,s,u,c,_,_,_,b,v⟩ := (badRun r p).mp z
  have d := v ⟨_,a⟩
  exact ⟨q,s,u,c,b,fun i => ⟨d i,unrestricted r (d i)⟩,
    FiniteInterpolation.Main.representable.mpr ⟨_,a⟩⟩

end FrontierResearch.OrdinaryInterpolation.Main
