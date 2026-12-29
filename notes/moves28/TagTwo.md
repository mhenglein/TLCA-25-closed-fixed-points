# One exceptional block at two keys · Lean input

28 December 2026 · [Reproduction](rows-replay.md)

[Test history](moving.md) and [review](../../reviews/moves28/rows.md). Replayed separately from the combined theorem.

SHA-256 `8a064434fc28c2cd5537e4ece73b95185eca99fb260ee6ddce6cfec29ff6f8ed`

```lean
-- Repaired version is kept as a separate named stdin source for handoff.
import FrontierResearch.JointImages.Block
import FrontierResearch.JointImages.Test
import FrontierResearch.AffineIterates

namespace FrontierResearch.TagARepaired
open T Factor Bohm Histories
open JointImages.Block JointImages.Test
open Injective (box boxCongr fst fstBox project)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def pi (i : Bool) : Closed := lam (lam (var (if i then none else some none)))
def key (i : Bool) : Closed := omegaTerm ·ₗ pi i
def onKey (x : Closed) : Prop :=
  Beta (fst x) (key false) ∨ Beta (fst x) (key true)

theorem piNormal (i : Bool) : normal (pi i) = true := by cases i <;> rfl
theorem keyRigid (i : Bool) : Rigid (key i) := by
  exact AffineIterates.rigidPair Bohm.omegaRigid rfl (normalRigid (piNormal i))
theorem keyApart {i j : Bool} (h : Beta (key i) (key j)) : i = j := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  have a := Rigid.eq (keyRigid i) l
  have b := Rigid.eq (keyRigid j) r
  have c := a.symm.trans b
  cases i <;> cases j <;> first | rfl | cases c
theorem keyDistinct : ¬ Beta (key false) (key true) := by
  intro h
  exact Bool.noConfusion (keyApart h)
theorem searchAt (i : Bool) : Search (fun x => Beta (fst x) (key i)) := by
  exact JointImages.Test.compare (JointImages.Test.fstBuild .input)
    (.fixed (Data.syntaxOf (key i))) (fun _ => rfl) (fun _ => rfl)
theorem onKeySearch : Search onKey := by
  change Search (fun x => Beta (fst x) (key false) ∨ Beta (fst x) (key true))
  exact (searchAt false).union (searchAt true)
theorem onKeyClosed : ClosedUnder onKey := by
  intro x y e h
  rcases h with h | h
  · exact .inl ((Beta.app e.symm .refl).trans h)
  exact .inr ((Beta.app e.symm .refl).trans h)
def seed : Closed := box (key false) ident
theorem seedOnKey : onKey seed := .inl (fstBox _ _)
theorem classifier : ∃ C, Exact onKey C :=
  partition onKeySearch onKeyClosed seedOnKey
def TTag (C f t : Closed) := C ·ₗ box f t
def QTag (C t0 f' : Closed) := C ·ₗ box f' t0
theorem atKey (C : Closed) (h : Exact onKey C) (i : Bool) (t t0 : Closed) :
    Beta (TTag C (key i) t) (QTag C t0 (key i)) := by
  apply (h _ _).mpr
  cases i
  · exact .inr ⟨.inl (fstBox _ _), .inl (fstBox _ _)⟩
  exact .inr ⟨.inr (fstBox _ _), .inr (fstBox _ _)⟩
theorem openOn (C f t t0 : Closed) (e : Beta t t0) :
    Beta (TTag C f t) (QTag C t0 f) :=
  .app .refl (boxCongr .refl e)
def TOpen (C : Closed) (f : T (Option Empty)) (t : Closed) :=
  closedIn C ·ₗ box f (closedIn t)
def QOpen (C : Closed) (t0 : Closed) (f : T (Option Empty)) :=
  closedIn C ·ₗ box f (closedIn t0)
theorem openFresh (C t t0 : Closed) (e : Beta t t0) :
    Beta (TOpen C (var none) t) (QOpen C t0 (var none)) := by
  exact .app .refl (boxCongr .refl (weaken e Empty.elim))
theorem identNotKey (i : Bool) : ¬ Beta ident (key i) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  have a := Rigid.eq (rigidLam (rigidSpine none 0)) l
  have b := Rigid.eq (keyRigid i) r
  have c : ident = key i := a.symm.trans b
  cases c
theorem off (C : Closed) (h : Exact onKey C) (t t0 : Closed)
    (outside : ¬ Beta t t0) :
    ¬ Beta (TTag C ident t) (QTag C t0 ident) := by
  intro e
  rcases (h _ _).mp e with d | ⟨u,v⟩
  · exact outside (project d).2
  rcases u with u | u
  · exact (identNotKey false) ((fstBox _ _).symm.trans u)
  exact (identNotKey true) ((fstBox _ _).symm.trans u)
theorem pairKernel (C : Closed) (h : Exact onKey C) (f t g u : Closed) :
    Beta (C ·ₗ box f t) (C ·ₗ box g u) ↔
      Beta (box f t) (box g u) ∨
        ((Beta f (key false) ∨ Beta f (key true)) ∧
         (Beta g (key false) ∨ Beta g (key true))) := by
  constructor
  · intro e
    rcases (h _ _).mp e with e | ⟨p,q⟩
    · exact .inl e
    right
    constructor
    · rcases p with p | p
      · exact .inl ((fstBox _ _).symm.trans p)
      exact .inr ((fstBox _ _).symm.trans p)
    · rcases q with q | q
      · exact .inl ((fstBox _ _).symm.trans q)
      exact .inr ((fstBox _ _).symm.trans q)
  · rintro (e | ⟨p,q⟩)
    · exact (h _ _).mpr (.inl e)
    apply (h _ _).mpr
    right
    constructor
    · rcases p with p | p
      · exact .inl ((fstBox _ _).trans p)
      exact .inr ((fstBox _ _).trans p)
    · rcases q with q | q
      · exact .inl ((fstBox _ _).trans q)
      exact .inr ((fstBox _ _).trans q)
theorem control (t0 : Closed) :
    ∃ C, Exact onKey C ∧
      (∀ i t, Beta (TTag C (key i) t) (QTag C t0 (key i))) ∧
      (∀ f t, Beta t t0 → Beta (TTag C f t) (QTag C t0 f)) ∧
      (∀ t, ¬ Beta t t0 → ¬ Beta (TTag C ident t) (QTag C t0 ident)) := by
  obtain ⟨C,h⟩ := classifier
  refine ⟨C,h,?_,?_,?_⟩
  · intro i t; exact atKey C h i t t0
  · intro f t e; exact openOn C f t t0 e
  intro t e; exact off C h t t0 e
#print axioms control
end FrontierResearch.TagARepaired
```
