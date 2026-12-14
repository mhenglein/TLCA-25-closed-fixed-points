import FrontierResearch.RepresentedActions.Range

/-! For this presentation the unrestricted operator always has additional
    fixed points. Their components miss the entire encoded subsystem. -/
namespace FrontierResearch.RepresentedActions.Outside
open T Stages Recurrence LiteralReturn Tags Cover
open Injective (box subBox boxCongr project it itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q : Closed} {c : Stages.Data} {i j k : Nat}

open Canonical (matrix subMatrix)
open Range (route)
variable {s : System α} {a : α}

def template (c : Stages.Data) : Shorten.Template :=
  matrix (w c.e) (w c.s) (w c.d) (w c.t) (box (var none) (BohmSeed.tag 1))

def seed (c : Stages.Data) (i : Nat) := Shorten.state (template c) i

theorem out (c : Stages.Data) (X : Closed) :
    Shorten.out (template c) X = J c (stepTag X) := by
  rw [J,outBody]
  simp only [Shorten.out,template,sub,subMatrix,w,cancel,subBox,plug,BohmSeed.tagSub]
  rfl

theorem seedFixed (c : Stages.Data) (i : Nat) : Fixed (action c) (seed c i) := by
  have e : Beta (Shorten.fn (template c) ·ₗ seed c i) (Shorten.out (template c) (seed c i)) :=
    .root
  exact (unary c _).trans (by rw [← out]; exact e.symm.trans (Shorten.fixed _ _))

theorem past (l : Red (seed c i) R) (r : Red (lab c X) R) :
    Red (J c (stepTag (seed c i))) R := by
  rcases Shorten.casesState l with ⟨_,e⟩ | h
  · obtain ⟨_,u,_⟩ := Shorten.binder r
    cases e.symm.trans u
  · rwa [out] at h

variable (t : Tape s c)
include t

theorem disjoint {X R : Closed} (l : Red (seed c i) R) (r : Red (lab c X) R) : False := by
  rcases route t (Y := X) (j := 0) Range.tagsApart (past l r) r with ⟨e,_⟩ | u
  · contradiction
  · obtain ⟨_,_,_,_,p,q,lt⟩ := u
    exact disjoint p q
termination_by nodes R

theorem miss (i : Nat) : ¬inside s c (seed c i) := by
  rintro ⟨_,e⟩
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact disjoint t l r

theorem diff (ne : i ≠ j) : ¬Beta (seed c i) (seed c j) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  have apart : stepTag (seed c i) ≠ stepTag (seed c j) := by
    intro h
    have u := (separateBox h).1
    exact ne (witnessDistinct _ _ (by rw [(app.inj u).2]; exact .refl))
  refine Shorten.separate (b := template c) ne ?_ l r
  intro U a b
  rw [out] at a b
  rcases route t (j := 1) apart a b with ⟨_,h⟩ | ⟨_,_,_,_,p,q,_⟩
  · exact h
  · exact (disjoint t p q).elim

theorem distinct : Infinite (action c) := by
  refine ⟨seed c,seedFixed c,?_⟩
  intro i j e
  exact Classical.byContradiction fun ne => diff t ne e

omit t in
theorem outsideComponent (m : Menu s c) (i : Nat) (a : α) :
    ¬Histories.Meet (action c) (seed c i) (copy s c a) :=
  fun h => miss m.toTape i (Range.component m h ⟨a,.refl⟩)

end FrontierResearch.RepresentedActions.Outside
