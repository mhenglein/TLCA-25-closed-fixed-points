import FrontierResearch.AnchoredTags.Edge

/-! Every proposed meeting with a datum, a productive call, a direct tag
or a differently indexed escape forces a strictly smaller meeting. -/
namespace FrontierResearch.AnchoredTags.Escape
open T Recurrence LiteralReturn Slots Probe Skew Table Calls Edge
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {c : Stages.Data} {X Y P Q R u v x y : Closed}
local infixl:70 " ·ₗ " => T.app

open Projection (InRange rangeIff)
open Outer (Front)
open Pool (mix)

def Rival (c : Stages.Data) (i : Nat) (X : Closed) :=
  Listed c X ∨ ∃ j, i ≠ j ∧ X = Skew.point c j

theorem front (i : Nat) (c : Stages.Data) :
    Front (Skew.core c) (Skew.code (witness i)) (Skew.point c i) := ⟨_,_,rfl,.refl,.refl⟩

theorem impossible (g : Rival c i X) (l : Front (Skew.core c) (Skew.code (witness i)) R)
    (r : Red X R) : False := by
  rcases g with (g | ⟨_,_,rfl⟩) | ⟨_,ne,rfl⟩
  · rcases expose g r with b | ⟨_,_,b⟩
    · exact noState l b
    · exact mix l b
  · exact noSlot l r
  rcases stops r with p | p
  · exact ne (apart l p)
  exact noSlot l p

theorem different (g : Rival c i X) : Skew.point c i ≠ X := by
  intro e
  cases e
  exact impossible g (front _ _) .refl

variable (s : ListData (full c))
include s

theorem partner (g : Rival c i X) (l : Red (first c (Skew.point c i)) R)
    (r : Red (first c X) R) :
    ∃ Y, Rival c i Y ∧ Shorten.Smaller (Skew.point c i) Y R := by
  rcases same s (different g) l r with b | ⟨_,d,b⟩
  · exact ⟨_,g,b⟩
  · exact ⟨_,.inl d,b⟩

theorem down (g : Rival c i X) (l : Red (Skew.point c i) R) (r : Red X R) :
    ∃ Y, Rival c i Y ∧ Shorten.Smaller (Skew.point c i) Y R := by
  rcases stops l with p | p
  · exact (impossible g p r).elim
  rcases g with (g | ⟨_,_,rfl⟩) | ⟨j,ne,rfl⟩
  · rcases expose g r with b | ⟨Z,d,b⟩
    · exact (beforeSlot b p).elim
    have a : Red (LiteralReturn.next c Z) R := (Slots.unroll _ _).trans b
    obtain ⟨_,u,v,t⟩ := rightSlot p a
    obtain ⟨_,k,e⟩ := partner s (.inl (.inl d)) u v
    exact ⟨_,k,weaken e t⟩
  · obtain ⟨_,u,v,t⟩ := rightSlot p r
    obtain ⟨_,k,e⟩ := other s _ u v (by decide)
    exact ⟨_,.inl k,weaken e t⟩
  rcases stops r with b | b
  · exact (noSlot b p).elim
  obtain ⟨_,u,v,t⟩ := rightSlot p b
  obtain ⟨_,k,e⟩ := partner s (.inr ⟨j,ne,rfl⟩) u v
  exact ⟨_,k,weaken e t⟩

theorem noJoin {X R : Closed} (g : Rival c i X) (l : Red (Skew.point c i) R) (r : Red X R) :
    False := by
  obtain ⟨_,d,_,u,v,t⟩ := down s g l r
  exact noJoin d u v
termination_by nodes R

theorem disjoint (g : Rival c i X) : ¬ Beta (Skew.point c i) X := by
  intro h
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  exact noJoin s g l r

theorem outside (i : Nat) : ¬ InRange (op c 0) (Skew.point c i) := by
  intro g
  obtain ⟨u,v,e⟩ := rangeIff.mp g
  exact disjoint s (.inl (.inr ⟨u,v,rfl⟩)) (e.trans (outs c u v))

theorem infinite : Infinite (candidate c) := by
  refine ⟨Skew.point c,Skew.fixed c,?_⟩
  intro i j h
  exact Classical.byContradiction fun ne => disjoint s (.inr ⟨j,ne,rfl⟩) h

end FrontierResearch.AnchoredTags.Escape
