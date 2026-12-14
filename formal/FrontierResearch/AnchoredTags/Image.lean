import FrontierResearch.AnchoredTags.Result

/-! For a list printing just the specified extras, the first reader returns
a label precisely on the data. The hypothesis refers to literal tag stops. -/
namespace FrontierResearch.AnchoredTags.Image
open T Stages LiteralReturn Probe Calls Result
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {c : Stages.Data} {X Y P Q R u v x y : Closed}
local infixl:70 " ·ₗ " => T.app

open Projection (InRange rangeIff)
open ClosedChoices.Peel (Pass)
open Injective (box)

def Extra (c : Data) (X : Closed) :=
  (∃ t, X = family c t) ∨ (∃ P, Pass P ∧ X = P ·ₗ Unary.F c)

def Prints (c : Data) :=
  ∀ i R, Red (program c i) R → (∃ f t, R = f ·ₗ t) ∨
    (∃ u v, Exposed c u v R) ∨ ∃ X j, Extra c X ∧ Red (box X (witness j)) R

theorem atAnchor (a : Attached c) (b : ∀ y, Pass y → Connect c (y ·ₗ Unary.F c))
    (g : Extra c X) : Beta X (anchor c) := by
  rcases g with ⟨_,rfl⟩ | ⟨_,p,rfl⟩
  · exact anchorValue a _
  · exact collapse b p

theorem hit (a : Attached c) (b : ∀ y, Pass y → Connect c (y ·ₗ Unary.F c))
    (m : Prints c) {k : Address} (l : Red (box X (witness 1)) R) (r : Red (program c k) R) :
    InRange (op c 0) X := by
  have use {u v Z : Closed} {j : Nat} (g : Red (box Z (witness j)) R)
      (d : Beta Z (dataAt c u v)) : InRange (op c 0) X := by
    obtain ⟨_,p,q,_⟩ := (joinBox l g).2
    exact rangeIff.mpr ⟨u,v,p.sound.trans (q.sound.symm.trans (d.trans (outs c u v).symm))⟩
  rcases m k R r with ⟨_,_,e⟩ | ⟨_,_,g⟩ | ⟨_,_,h,g⟩
  · obtain ⟨_,_,f,_⟩ := PairedReturn.Read.boxRed l
    cases e.symm.trans f
  · cases g with
    | plain t => cases (joinBox l t).1
    | forward t | backward t => exact use t .refl
  · exact use g (atAnchor a b h)

theorem iffData (a : Attached c) (b : ∀ y, Pass y → Connect c (y ·ₗ Unary.F c))
    (m : Prints c) (d : Covers c) (X : Closed) :
    (∃ u v, Beta (op c 1 ·ₗ X) (SwapLabels.label (op c 0) u v)) ↔ InRange (op c 0) X := by
  constructor
  · rintro ⟨u,v,e⟩
    obtain ⟨_,l,r⟩ := churchRosser.mp ((applyOp c 1 X).symm.trans (e.trans (labels c _ _)))
    have ne : box X (witness 1) ≠ box (box u v) (witness 0) :=
      fun h => SwapLabels.witnessNe (i := 1) (j := 0) (by decide)
        (by rw [(separateBox h).2]; exact .refl)
    obtain ⟨_,w,f,_,p,q,_⟩ := leave (Links.extract l r) ne
    cases w with
    | start => exact (f rfl).elim
    | stop => cases (joinBox p q).1
    | first k => exact hit a b m (k := (k,false)) p q
    | second k => exact hit a b m (k := (k,true)) p q
  · intro t
    obtain ⟨u,v,e⟩ := rangeIff.mp t
    exact ⟨_,_,(Beta.app .refl e).trans (dataEquations d u v).1⟩

end FrontierResearch.AnchoredTags.Image
