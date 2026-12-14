import FrontierResearch.Links

/-! A cut of the actual literal ends. The competitors need not be
closed under reduction. Both sides use exact endpoints at binders. -/
namespace FrontierResearch.RotatingSeeds.Partition
open T Stages Recurrence Links
set_option autoImplicit false

def out (c : Data) (X : Closed) := Shorten.out (body c) X

def Next (c : Data) (S : Closed → Prop) :=
  ∀ {X b}, S X → Red X (lam b) → ∃ Y, S Y ∧ Red (out c Y) (lam b)

structure Cut (c : Data) (A B : Closed → Prop) : Prop where
  pair : ∀ k, (A (entry c k) ∧ A (twice c k)) ∨ (B (entry c k) ∧ B (twice c k))
  disjoint : ∀ {X}, A X → B X → False
  early : ∀ {X Y P Q}, A X → B Y → Red X (app P Q) → Red Y (app P Q) → False
  left : Next c A
  right : Next c B

variable {c : Data} {A B : Closed → Prop} {X Y U V R : Closed}

theorem endpoints (h : Cut c A B) (p : A X) (q : B Y) (g : Vertex c X Y U) :
    A U ∨ B U := by
  cases g with
  | start => exact .inl p
  | stop => exact .inr q
  | first k =>
    rcases h.pair k with a|b
    · exact .inl a.1
    · exact .inr b.1
  | second k =>
    rcases h.pair k with a|b
    · exact .inl a.2
    · exact .inr b.2

def Below (A B : Closed → Prop) (R : Closed) :=
  ∀ {M N P}, A M → B N → Red M P → Red N P → nodes P < nodes R → False

theorem along (h : Cut c A B) (p : A X) (q : B Y) (ih : Below A B R)
    (g : Chain c X Y (nodes R) U V) : A U ↔ A V := by
  induction g with
  | refl _ => exact Iff.rfl
  | link k =>
    rcases h.pair k with a|b
    · exact ⟨fun _ => a.2, fun _ => a.1⟩
    · exact ⟨fun u => (h.disjoint u b.1).elim, fun v => (h.disjoint v b.2).elim⟩
  | join m n l r lt =>
    constructor
    · intro a
      exact (endpoints h p q n).resolve_right (fun b => ih a b l r lt)
    · intro a
      exact (endpoints h p q m).resolve_right (fun b => ih a b r l lt)
  | symm _ s => exact s.symm
  | trans _ _ s t => exact s.trans t

theorem late (h : Cut c A B) (p : A X) (q : B Y) (ih : Below A B R)
    (l : Red (out c X) R) (r : Red (out c Y) R) : False :=
  h.disjoint ((along h p q ih (Links.extract l r)).mp p) q

theorem avoid (h : Cut c A B) {X Y R : Closed} (p : A X) (q : B Y)
    (l : Red X R) (r : Red Y R) : False := by
  cases R with
  | var x => exact nomatch x
  | app _ _ => exact h.early p q l r
  | lam b =>
    obtain ⟨_,d,j⟩ := h.left p l
    obtain ⟨_,e,k⟩ := h.right q r
    refine late h d e ?_ j k
    intro M N P u v f g lt
    exact avoid h u v f g
termination_by nodes R

theorem separate (h : Cut c A B) (p : A X) (q : B Y) : ¬ Beta X Y := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact avoid h p q l r

end FrontierResearch.RotatingSeeds.Partition
