import FrontierResearch.ZeroReturn.Controls
import FrontierResearch.TheoryReturn.Wide

/-! One answer with two separate proofs. The anchor equations use the
    same two original pairs for every classifier. -/
namespace FrontierResearch.TheoryReturn.Anchors
open T Factor Slots Recurrence LiteralReturn Stages SuffixReturn Rules Projection SwapLabels
local infixl:70 " ·ₗ " => T.app

open RawChange.Ground (generated along context)
variable {C U V X Y M N : Closed} {p q : Pair} {c : Data} {f : Family}

abbrev diag : Pair := (witness 0,witness 0)
abbrev transposed : Pair := (witness 0,witness 1)
abbrev name (C : Closed) (p : Pair) := label C p.1 p.2
abbrev point (C : Closed) (p : Pair) := out C p.1 p.2

def Joins (C X : Closed) (p q : Pair) :=
  Equations.Extend X (point C q) (name C p) (name C q)

def Hit (C X : Closed) :=
  ∃ p, Joins C X p diag ∧ Joins C X p transposed

def Fits (C X : Closed) (p q : Pair) :=
  ∃ u, Beta (u ·ₗ X) (name C p) ∧ Beta (u ·ₗ point C q) (name C q)

theorem localProof (h : Fits C X p q) : Joins C X p q := by
  obtain ⟨u,l,r⟩ := h
  exact along (generated _) (context (generated _) u (.add ⟨rfl,rfl⟩)) l r

theorem necessary (h : Laws C U V) (X : Closed) : Hit C X := by
  obtain ⟨a,b,x,_⟩ := h.1 X
  exact ⟨(a,b),localProof ⟨U,x,h.2 _ _⟩,localProof ⟨U,x,h.2 _ _⟩⟩

theorem sameClass (h : Beta X (point C q)) (j : Joins C X p q) :
    Beta (name C p) (name C q) := Equations.collapse h j

theorem mismatch : ¬ E diag transposed := by
  rintro (h|h|⟨_,s,_⟩)
  · exact witnessNe (i := 0) (j := 1) (by decide) h.2
  · exact witnessNe (i := 0) (j := 1) (by decide) h.2
  · exact notDiagonal s .refl

theorem narrow (s : Table.ListData c f) (d : Descent.Numbers c)
    (z : Close c f) (h : Requests c f) (v : Covers c) :
    ¬ Hit (op c 0) (mixed c diag transposed) := by
  rintro ⟨p,l,r⟩
  have a : E diag.swap diag := .inl ⟨.refl,.refl⟩
  have b : E transposed.swap transposed := flipE (pairRelSwapSelf (1 : Fin 2))
  exact mismatch (Separate.conflict s d z h v (p := p) a b l r)

theorem wide (s : First.Schedule c) (x : Wide.Basic M) (y : Wide.Basic N) :
    ¬ Hit (op c 0) (enc M N) := by
  rintro ⟨p,l,r⟩
  have u := Wide.preserved x y s (p := p) (q := diag) (t := diag) l
  have v := Wide.preserved x y s (p := p) (q := transposed) (t := transposed) r
  have a : ¬ Wide.selected diag := fun h => notDiagonal h .refl
  have b : Wide.selected transposed := .inl ⟨.refl,.refl⟩
  have e := u.symm.trans v
  simp [Wide.color,Links.mark,a,b] at e

theorem data (h : ∀ p, Beta (U ·ₗ point C p) (name C p)) (p : Pair) : Hit C (point C p) :=
  ⟨p,localProof ⟨U,h p,h _⟩,localProof ⟨U,h p,h _⟩⟩

theorem allMixed (w : First.Wide c) (p : Pair) (b : Closed) :
    Hit (op c 0) (enc (name (op c 0) p) b) := by
  have l := (First.visible w p b).1
  exact ⟨p,localProof ⟨op c 1,l,(First.visible w diag _).1⟩,
    localProof ⟨op c 1,l,(First.visible w transposed _).1⟩⟩

theorem otherOrder (h : ∀ p, Beta (U ·ₗ point C p) (name C p)) (p : Pair) :
    Joins C (enc (name C p) (name C p)) p p ∧
    Joins C (enc (name C p) (name C p)) p p.swap := by
  refine ⟨.base .refl,?_⟩
  let X := enc (name C p) (name C p)
  have e : Equations.Extend X (point C p.swap) X (point C p.swap) := .add ⟨rfl,rfl⟩
  have t : Equations.Extend X (point C p.swap) X (point C p) :=
    along (generated _) (context (generated _) L e) (swap _ _) (swap _ _)
  exact along (generated _) (context (generated _) U (.chain (.flip t) e)) (h _) (h _)

end FrontierResearch.TheoryReturn.Anchors
