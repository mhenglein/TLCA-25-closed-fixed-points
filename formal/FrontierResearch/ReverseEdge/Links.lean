import FrontierResearch.FiniteSections.Results
import FrontierResearch.FiniteSections.Reach
import FrontierResearch.Equations

/-! One congruence for all finite counts and all finite interpolation problems. -/
namespace FrontierResearch.ReverseEdge.Links
open T Factor RawChange.Ground Generator FiniteSections Tail FiniteIterates Menu BohmSeed
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (Periodic periodicCongr)
variable {l t : List Closed}

/-- Both program shapes are needed for the search. The second one admits
every closed term up to conversion. Candidate comparisons use actual syntax. -/
def Written (F : Closed) :=
  ∃ d, F = Codes.operator (Interpret.term d) ∨ F = ident ·ₗ Interpret.term d

def Edge (l : List Closed) (X Y : Closed) :=
  ∃ F, Written F ∧ SameOn (pad F AllPoints.U) (tag 1 :: l) ∧ Periodic F X ∧ Periodic F Y

abbrev Gamma (l : List Closed) := Gen (Edge l)

def Common (X Y : Closed) := ∀ l, Gamma l X Y

theorem theory (l : List Closed) : Theory (Gamma l) := generated _

theorem common : Theory Common :=
  ⟨fun e _ => .base e,fun e l => .flip (e l),fun a b l => .chain (a l) (b l),
    fun a b l => .apply (a l) (b l)⟩

theorem lower (h : l ⊆ t) (e : Gamma t X Y) : Gamma l X Y := by
  refine least (theory l) ?_ e
  rintro _ _ ⟨F,v,d,a,b⟩
  exact .add ⟨F,v,fun u m => d u (List.cons_subset_cons _ h m),a,b⟩

theorem transfer (e : Beta G F) (h : ¬ Infinite F) : ¬ Infinite G := by
  rintro ⟨p,w,n⟩
  exact h ⟨p,fun i => (Beta.app e.symm .refl).trans (w i),n⟩

theorem finite (h : ¬ Infinite F) (a : Periodic F X) (b : Periodic F Y) :
    Common X Y := by
  obtain ⟨d,e⟩ := Interpret.covers F
  have v := (identFixed _).trans e
  have p := transfer ((constApply _ AllPoints.U).trans v) h
  intro l
  exact .add ⟨_,⟨d,.inr rfl⟩,fun _ _ => Tag.same p _ _,
    periodicCongr v.symm .refl a,periodicCongr v.symm .refl b⟩

theorem detects (a : Periodic F X) (b : Periodic F Y) (d : ¬ Gamma l X Y) :
    Infinite F := Classical.byContradiction fun h => d (finite h a b l)

end FrontierResearch.ReverseEdge.Links
