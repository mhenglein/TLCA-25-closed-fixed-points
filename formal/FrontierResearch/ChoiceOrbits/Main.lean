import FrontierResearch.ChoiceOrbits.Separation

/-! One array of productive closed programs, independent of the
    operators at which they will be used. -/
namespace FrontierResearch.ChoiceOrbits.Main
open T Histories Equations RawChange.Ground Rows Separation
open Injective (it itCongr box fst snd fstBox sndBox subBox boxCongr Periodic periodicCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G A B X Y a b x y u v : Closed} {P : TailAssignments.Test} {s : Nat → Closed}

open TailAssignments (Table)
variable {z : Table}

/-- The two operators, positions and observers can all be different.
    A single periodic witness for each observer suffices. -/
def Separate (z : Table) (A B : Closed) :=
  ∀ i j m n, i ≠ j → ∀ F G H K x y : Closed,
    Periodic F x → Periodic G y → Beta (H ·ₗ x) A → Beta (K ·ₗ y) B →
    ¬ Beta (H ·ₗ (z i m ·ₗ F)) (K ·ₗ (z j n ·ₗ G))

theorem universal (ne : ¬ Beta A B) :
    ∃ z, Works z ∧ Cutoff z ∧ Separate z A B ∧
      ∀ i j m n, i ≠ j → ∀ F G, Fixed F A → Fixed G B →
        ¬ Beta (it F m (z i 0 ·ₗ F)) (it G n (z j 0 ·ₗ G)) := by
  have d := pairsTest [(A,B)] (by
    intro t h
    cases List.mem_singleton.mp h
    exact ne)
  obtain ⟨z,h,s,k⟩ := together d
  refine ⟨z,h,k,?_,?_⟩
  · intro i j m n ij F G H K x y p q l b
    exact apart s List.mem_cons_self ij p q l b
  intro i j m n ij F G p q
  exact differentTimes s List.mem_cons_self ij p q

def Avoid (F : Closed) (z : Table) :=
  ∀ i j, ∀ G H x y : Closed, Periodic G x → Periodic G y →
    Fixed F (H ·ₗ x) → Fixed F (H ·ₗ y) → ¬ Beta (H ·ₗ x) (H ·ₗ y) →
    ¬ Ends F (H ·ₗ (z i j ·ₗ G))

theorem detected (h : Detects (Different F)) :
    ∃ z, Works z ∧ Cutoff z ∧ Safe z (Different F) ∧ Avoid F z ∧
      ∀ A B, Different F A B → Separate z A B := by
  obtain ⟨z,b,g,c⟩ := together h
  exact ⟨z,b,c,g,fun _ _ _ _ _ _ => gap g,
    fun _ _ d _ _ _ _ ij _ _ _ _ _ _ => apart g d ij⟩

theorem finite (h : ¬ Infinite F) :
    ∃ z, Works z ∧ Cutoff z ∧ Safe z (Different F) ∧ Avoid F z ∧
      ∀ A B, Different F A B → Separate z A B :=
  detected (finiteTest h)

/-- This specializes the universal result to the very same F and
    identity observers. No conclusion that these orbits settle. -/
theorem components (d : Different F A B) :
    ∃ z, Works z ∧ ∀ i j, Meet F (z i 0 ·ₗ F) (z j 0 ·ₗ F) → i = j := by
  obtain ⟨z,h,_,_,g⟩ := universal d.2.2
  refine ⟨z,h,?_⟩
  rintro i j ⟨m,n,e⟩
  exact Classical.byContradiction fun w => g i j m n w F F d.1 d.2.1 e

def Returns (F : Closed) :=
  ∀ z, Works z → Cutoff z → ∃ i j, ∃ G H x y : Closed,
    Periodic G x ∧ Periodic G y ∧ Different F (H ·ₗ x) (H ·ₗ y) ∧
    Ends F (H ·ₗ (z i j ·ₗ G))

theorem notDetected (h : Returns F) : ¬ Detects (Different F) := by
  intro t
  obtain ⟨z,b,c,_,g,_⟩ := detected t
  obtain ⟨i,j,G,H,x,y,p,q,⟨a,d,n⟩,e⟩ := h z b c
  exact g i j G H x y p q a d n e

theorem sufficient (h : Returns F) : Infinite F :=
  Classical.byContradiction fun t => notDetected h (finiteTest t)

end FrontierResearch.ChoiceOrbits.Main
