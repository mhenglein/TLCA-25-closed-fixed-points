import FrontierResearch.AnchoredTags.Skew

/-! The first edge from a reader goes to its comparison partner or to a
printed tag of the same kind. Literal equality is handled separately. -/
namespace FrontierResearch.AnchoredTags.Edge
open T Stages Recurrence Slots LiteralReturn Pool Tags Table Calls Probe
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {c : Stages.Data} {X Y P Q R u v x y : Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box)
open SwapLabels (witnessNe)
def Listed (c : Data) (X : Closed) :=
  State c X ∨ ∃ u v, X = dataAt c u v

variable (s : ListData (full c))
include s

theorem firstStep {k : Address} (pos : 0 < i)
    (d : Shorten.Smaller (box X (witness i)) (program c k) R) :
    ∃ Z, Listed c Z ∧ Shorten.Smaller X Z R := by
  obtain ⟨_,l,r,t⟩ := d
  rcases s.stops k r with ⟨_,_,e,_⟩ | h
  · obtain ⟨_,_,f,_⟩ := PairedReturn.Read.boxRed l
    cases e.symm.trans f
  generalize s.fst k = u, s.snd k = v at h
  cases h with
  | old a =>
    cases a with
    | plain b =>
      have := (joinBox l b).1
      omega
    | forward b | backward b =>
      exact ⟨_,.inr ⟨_,_,rfl⟩,weaken (joinBox l b).2 t⟩
  | extra _ g b => exact ⟨_,.inl g,weaken (joinBox l b).2 t⟩

theorem takeEdge (pos : 0 < i)
    (ne : box X (witness i) ≠ box Y (witness j))
    (l : Red (J c (box X (witness i))) R) (r : Red (J c (box Y (witness j))) R) :
    (i = j ∧ Shorten.Smaller X Y R) ∨ ∃ Z, Listed c Z ∧ Shorten.Smaller X Z R := by
  obtain ⟨_,a,b,d⟩ := leave (Links.extract l r) ne
  cases a with
  | start => exact (b rfl).elim
  | stop =>
    obtain ⟨_,g,h,t⟩ := d
    obtain ⟨e,w⟩ := joinBox g h
    exact .inl ⟨e,weaken w t⟩
  | first k => exact .inr (firstStep s pos (k := (k,false)) d)
  | second k => exact .inr (firstStep s pos (k := (k,true)) d)

theorem other (x : Closed) {j : Nat} (l : Red (first c x) R)
    (r : Red (J c (box Y (witness j))) R) (ne : 1 ≠ j) :
    ∃ Z, Listed c Z ∧ Shorten.Smaller x Z R := by
  have d : box x (witness 1) ≠ box Y (witness j) :=
    fun h => witnessNe ne (by rw [(separateBox h).2]; exact .refl)
  exact (takeEdge s (by decide) d l r).resolve_left (fun b => ne b.1)

theorem same (ne : X ≠ Y) (l : Red (first c X) R) (r : Red (first c Y) R) :
    Shorten.Smaller X Y R ∨ ∃ Z, Listed c Z ∧ Shorten.Smaller X Z R := by
  have d : box X (witness 1) ≠ box Y (witness 1) := fun h => ne (separateBox h).1
  exact (takeEdge s (by decide) d l r).imp And.right id

omit s in
theorem rightSlot (l : Red (enc X Y) R) (r : Red (enc x y) R) :
    Shorten.Smaller Y y R := by
  obtain ⟨_,_,_,a,g⟩ := (Shape.raw _ _).follow l
  obtain ⟨_,_,_,b,h⟩ := (Shape.raw _ _).follow r
  obtain ⟨rfl,rfl⟩ := g.det h rfl
  exact ⟨_,a,b,(TwoClasses.Return.shapeSize g).2⟩

end FrontierResearch.AnchoredTags.Edge
