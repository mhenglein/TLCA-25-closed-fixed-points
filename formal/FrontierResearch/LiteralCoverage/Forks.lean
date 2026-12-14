import FrontierResearch.LiteralCoverage.Exact
import FrontierResearch.LiteralCoverage.Diagonal

/-! Each actual diagonal, and hence every pair of reducts of the
same closed term, must be available from the list. -/
namespace FrontierResearch.LiteralCoverage.Forks
open T Stages Directed.Project DiagonalTest.Steps
open Injective (box)
open Diagonal
set_option autoImplicit false
variable {c : Stages.Data} {X Y Z : Closed} {S : Closed → Prop}

theorem splitBox (p : Red X Y) (q : Red X Z) : Red (box X X) (box Y Z) :=
  .lam (.app (.app .refl (p.map (fun t => t.rename some))) (q.map (fun t => t.rename some)))

theorem every (h : Diagonal c) (W : Closed) : Printed c W := by
  apply Exact.all (search c) (zero c h) _ W
  rintro X Y ⟨M,e,q⟩ p
  exact ⟨M,e,q.trans (splitBox p p)⟩

theorem fork (h : Diagonal c) (p : Red X Y) (q : Red X Z) :
    ∃ M, End c M ∧ Red M (box Y Z) := by
  obtain ⟨M,e,r⟩ := every h X
  exact ⟨M,e,r.trans (splitBox p q)⟩

theorem sources (h : Diagonal c) (s : Prints c S) (X : Closed) :
    ∃ z, S z ∧ Red z X := by
  obtain ⟨M,e,r⟩ := every h X
  obtain ⟨z,k,p,_⟩ := s e r
  exact ⟨z,k,p⟩

theorem criterion (h : Diagonal c) (s : Prints c S) :
    (∀ Y Z, (∃ M, End c M ∧ Red M (box Y Z)) ↔ ∃ X, Red X Y ∧ Red X Z) := by
  intro Y Z
  constructor
  · rintro ⟨M,e,r⟩
    obtain ⟨X,_,p,q⟩ := s e r
    exact ⟨X,p,q⟩
  · rintro ⟨X,p,q⟩
    exact fork h p q

end FrontierResearch.LiteralCoverage.Forks
