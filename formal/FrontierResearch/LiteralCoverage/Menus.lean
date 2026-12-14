import FrontierResearch.LiteralCoverage.Develop
import FrontierResearch.LiteralCoverage.Open

/-! Start at an arbitrary representative of the common value.
The same sequence of open terms serves every finite collection of
requests. The input is inserted without any conversion in the endpoint. -/
namespace FrontierResearch.LiteralCoverage.Menus
open T FiniteSections.Live
open Develop (step)
set_option autoImplicit false
variable {m a : T Unit} {W V X : Closed}

def ConstantOnZeros (m : T Unit) (W : Closed) :=
  ∀ X, OpenLabels.Wait.Zero X → Beta (useAt m X) W

theorem exactAt (h : ConstantOnZeros m W) (X : Closed) :
    ∃ a, Red m a ∧ Red W (useAt a X) := by
  apply Exact.all (Open.search m W) (fun R z => Spine.meet z (h R z)) _ X
  rintro _ _ ⟨a,d,t⟩ p
  exact ⟨a,d,t.trans (Spine.insert a p)⟩

theorem eventually (h : ConstantOnZeros m W) (v : Beta W V) (X : Closed) :
    ∃ i, ∀ j ≥ i, Red V (useAt (step j m) X) := by
  obtain ⟨a,d,p⟩ := exactAt (m := m) (W := V) (fun _ z => (h _ z).trans v) X
  obtain ⟨i,k⟩ := Develop.after d
  exact ⟨i,fun j w => p.trans (Probes.subRed _ (k j w))⟩

def Reaches (m : T Unit) (u : Closed × Closed) := Red u.1 (useAt m u.2)

theorem together (h : ConstantOnZeros m W) (l : List (Closed × Closed))
    (b : ∀ u ∈ l, Beta W u.1) :
    ∃ i, ∀ j ≥ i, ∀ u ∈ l, Reaches (step j m) u := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons u l ih =>
    obtain ⟨i,p⟩ := eventually h (b u (by simp)) u.2
    obtain ⟨k,q⟩ := ih (fun v r => b v (List.mem_cons_of_mem _ r))
    refine ⟨max i k,?_⟩
    intro j d v r
    rcases List.mem_cons.mp r with rfl|s
    · exact p j (Nat.le_trans (Nat.le_max_left _ _) d)
    · exact q j (Nat.le_trans (Nat.le_max_right _ _) d) v s

theorem allClosed (h : ConstantOnZeros m W) (X : Closed) : Beta (useAt m X) W := by
  obtain ⟨_,p,w⟩ := exactAt h X
  exact (Probes.subRed _ p).sound.trans w.sound.symm

end FrontierResearch.LiteralCoverage.Menus
