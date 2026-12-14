import FrontierResearch.AxisWeight.Insert

/-! Find the earliest diagonal link. Every different value has a link
    later in the very same list, without a cofinality premise. -/
namespace FrontierResearch.AxisWeight.Diagonal
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules
open TheoryReturn.Anchors (diag transposed mismatch)
open AnchorRows.Pins AnchorRows.Feedback
open Injective (box project boxCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
open _root_.FrontierResearch.AxisWeight.Insert Stages

variable {c : Stages.Data} {k i : Nat} {M N X Y : Closed}

def Line (c : Stages.Data) (k : Nat) (x : Closed) :=
  Beta (raw x x) (entry c k) ∧ Beta (raw ident ident) (twice c k)
structure First (c : Stages.Data) (k : Nat) (x : Closed) : Prop where
  line : Line c k x
  first : ∀ i y, Line c i y → k ≤ i

theorem chooseFrom (l : Line c k X) : ∃ i u, First c i u := by
  induction k using Nat.strongRecOn generalizing X with
  | ind n ih =>
    by_cases h : ∃ i y, i < n ∧ Line c i y
    · obtain ⟨_,_,j,a⟩ := h
      exact ih _ j a
    · exact ⟨n,X,l,fun i y d => Nat.le_of_not_lt (fun b => h ⟨i,y,b,d⟩)⟩

theorem choose (d : Covers c) : ∃ i u, First c i u := by
  obtain ⟨k,p⟩ := d.diag ident
  exact chooseFrom (c := c) (X := ident) (k := k) p

theorem level (e : Beta M N) : Beta (item c i M) (item c i N) :=
  .app (.app .refl (.app .refl (Factor.weaken e some))) .refl

theorem earlier (b : k ≤ i) (e : Beta (item c i M) (item c i N)) :
    Beta (item c k M) (item c k N) := by
  induction b with
  | refl => exact e
  | step _ ih => exact ih (Links.lower e)

theorem other (d : Covers c) (a : First c k X) (ne : ¬ Beta Y X) :
    Beta (item c (k+1) (raw Y Y)) (item c (k+1) (twice c k)) := by
  obtain ⟨i,l,r⟩ := d.diag Y
  have h := a.first i Y ⟨l,r⟩
  have n : i ≠ k := by
    rintro rfl
    exact ne (project (project (l.trans a.line.1.symm)).1).1
  exact earlier (i := i) (by omega) ((level l).trans
    ((Links.meet c i).trans (level (r.symm.trans a.line.2))))

theorem erase (d : Covers c) (a : First c k X) (ne : ¬ Beta Y X) (M : Closed) :
    Beta (Insert.write c k M (raw Y Y)) (J c M) :=
  same (other d a ne)

def Reflects (c : Stages.Data) :=
  ∀ x y, Beta (value c x y) (value c ident ident) → Beta x y

theorem reflects (e : Realizes 1 (C c)) : Reflects c := by
  intro x y h
  rcases (AnchorRows.Count.convertReal.mp e (x,y) (ident,ident)).mp h with p|p|⟨_,_,p⟩
  · exact p.1.trans p.2.symm
  · exact p.1
  · exact (notDiagonal p .refl).elim

theorem read {s t : Closed} (a : First c k X)
    (b : Beta (Insert.write c k M (raw s t)) (J c M)) :
    Beta (value c s t) (value c ident ident) :=
  (cancelEntry b).symm.trans ((ends c k).symm.trans (image c a.line.2.symm))

end FrontierResearch.AxisWeight.Diagonal
