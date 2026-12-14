import FrontierResearch.LateSources.Probe
import FrontierResearch.DiagonalTest.Steps

/-! The zero probes must already occur on any list giving the diagonal
law. No effectiveness or common-source condition enters the first test. -/
namespace FrontierResearch.LateSources.Cover
open T Stages Probe Directed.Budget Directed.Project DiagonalTest.Steps
open Injective (box)
open PairedReturn.Read (boxRed)
set_option autoImplicit false
variable {c : Data} {R X Y : Closed} {S : Closed → Prop}

def Diagonal (c : Data) : Prop :=
  ∀ x, Beta (cell c x x) (cell c ident ident)

theorem different (z : Zero R) : ¬ Beta (wrap R) ident := by
  intro h
  obtain ⟨v,t⟩ := reaches z h.symm
  have s : Rigid ident := rigidLam (rigidSpine none 0)
  cases s.eq t

/-- The positive diagonal comparison at a nonidentity input has
to exhibit an actual pair reduct of one end. -/
theorem printed (d : Diagonal c) (n : ¬ Beta X ident) :
    ∃ M u v, End c M ∧ Red M (box u v) ∧ Red X u ∧ Red X v := by
  obtain ⟨_,p⟩ := compareIff.mp (d X)
  obtain ⟨M,k,_,t,r⟩ := project p
  obtain ⟨u,v,rfl,l,h⟩ := boxRed (erase t)
  rcases k with rfl | w
  · obtain ⟨_,_,q,g,_⟩ := boxRed r
    obtain ⟨rfl,rfl⟩ := LiteralReturn.separateBox q
    exact (n (l.sound.trans g.sound.symm)).elim
  · exact ⟨M,u,v,w,r,l,h⟩

theorem pair (d : Diagonal c) (z : Zero R) :
    ∃ M u v, End c M ∧ Red M (box u v) ∧
      Beta u (wrap R) ∧ Beta v (wrap R) := by
  obtain ⟨M,u,v,e,p,q,r⟩ := printed d (different z)
  exact ⟨M,u,v,e,p,q.sound.symm,r.sound.symm⟩

theorem source (d : Diagonal c) (p : Prints c S) (z : Zero R) :
    ∃ y, S y ∧ Beta y (wrap R) := by
  obtain ⟨M,u,v,e,r,q,_⟩ := pair d z
  obtain ⟨y,t,a,_⟩ := p e r
  exact ⟨y,t,a.sound.trans q⟩

/-- Every target cell has a binder representative. -/
theorem cellHead (c : Data) (X Y : Closed) : ∃ t, Red (cell c X Y) (lam t) := by
  unfold cell LiteralReturn.J
  rw [outBody]
  exact ⟨_,.refl⟩

end FrontierResearch.LateSources.Cover
