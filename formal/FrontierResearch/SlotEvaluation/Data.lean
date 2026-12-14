import FrontierResearch.SlotEvaluation.Detection
import FrontierResearch.FiniteSections.Reach
import FrontierResearch.FiniteSections.Results

/-! Finite interpolation and actual retraction give local and global
implementations of paths on classifier data. -/
namespace FrontierResearch.SlotEvaluation.Data
open T Factor Projection Slots FiniteInterpolation Observe Route
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Trial (FiniteTests)
variable {P : Closed → Closed → Prop} {l : List Closed}

theorem readers (a : SwapLabels.Realizes n C) (c : FiniteTests C)
    (d : ∀ X ∈ l, InRange C X) : Readable (fun X => X ∈ l) := by
  obtain ⟨Q,r,t⟩ := FiniteSections.Cycles.fit a c l d [omegaTerm] []
  obtain ⟨_,_,e⟩ := rangeIff.mp (r omegaTerm (by simp)).1
  obtain ⟨U,V,g⟩ := Slots.uniform e
  exact ⟨U,V,fun X i => (t.1 X i).1.symm.trans (g X)⟩

theorem localPath (a : SwapLabels.Realizes n C) (c : FiniteTests C)
    (p : Path P) (x : InRange C X) (e : P X Y)
    (l : List Closed) (d : ∀ z ∈ l, InRange C z) :
    Implement P (fun z => z ∈ X :: l) := by
  have u : ∀ z ∈ X :: l, InRange C z := by
    intro z i
    rcases List.mem_cons.mp i with rfl|h
    · exact x
    exact d _ h
  exact extend (readers a c u) p List.mem_cons_self e

theorem globalPath (r : Retracts C R) (p : Path P) (x : InRange C X) (e : P X Y) :
    Implement P (InRange C) := by
  obtain ⟨_,_,b⟩ := rangeIff.mp (r.1 omegaTerm)
  obtain ⟨U,V,g⟩ := Slots.uniform b
  exact extend ⟨U,V,fun Z i => (r.2 Z i).symm.trans (g Z)⟩ p x e

theorem demands (a : SwapLabels.Realizes n C) (c : FiniteTests C)
    (p : Path P) (x : InRange C X) (y : InRange C Y)
    (u : P X U) (v : P Y V) (e : ¬ Beta U V) :
    FiniteSections.Reach.Large U ∧ ∀ l, FiniteSections.Results.Allows U l := by
  obtain ⟨H,k⟩ := localPath a c p x u [Y] (by simpa using y)
  have b := Route.unique p (k _ List.mem_cons_self) u
  have g := Route.unique p (k _ (List.mem_cons_of_mem _ List.mem_cons_self)) v
  have j : ¬ Beta (H ·ₗ X) (H ·ₗ Y) := fun i => e (b.symm.trans (i.trans g))
  exact ⟨FiniteSections.Reach.strict a c x y j b,FiniteSections.Results.data a c x y j b⟩

end FrontierResearch.SlotEvaluation.Data
