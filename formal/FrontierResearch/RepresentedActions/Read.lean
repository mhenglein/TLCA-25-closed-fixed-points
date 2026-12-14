import FrontierResearch.RepresentedActions.Tags

/-! Preservation of distinct labels follows by strict descent on the endpoint
    of an individual join, even when the operation tables refer to the labels. -/
namespace FrontierResearch.RepresentedActions.Read
open T Stages Recurrence LiteralReturn Tags
open Injective (box subBox boxCongr project it itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q : Closed} {c : Stages.Data} {i j k : Nat}

variable {s : System α} {a b : α} (t : Tape s c)

def Source (s : System α) (c : Stages.Data) (X : Closed) :=
  (∃ y a, X = dataTag y ∧ s.code y a) ∨ ∃ i, X = program c i

theorem vertex (h : s.code P a) (g : s.code Q b)
    (v : Links.Vertex c (dataTag P) (dataTag Q) X) : Source s c X := by
  cases v with
  | start => exact .inl ⟨_,_,rfl,h⟩
  | stop => exact .inl ⟨_,_,rfl,g⟩
  | first k => exact .inr ⟨(k,false),rfl⟩
  | second k => exact .inr ⟨(k,true),rfl⟩

theorem split (h : Source s c X) (r : Red X R) :
    (∃ i y z, X = program c i ∧ R = y ·ₗ z ∧ Red (last c i) z) ∨
    ∃ M, Printed s c M (t.assign X) ∧ Red M R := by
  rcases h with ⟨_,_,rfl,h⟩ | ⟨i,rfl⟩
  · rw [t.raw h]
    exact .inr ⟨_,.raw h,r⟩
  rcases LiteralReturn.Dispatch.stops (t.builds i) r with ⟨_,_,p,q⟩ | v
  · exact .inl ⟨_,_,_,rfl,p,q⟩
  · exact .inr ⟨_,t.stop i,v⟩

theorem walk (h : s.code P a) (g : s.code Q b) (ih : Lower s c k)
    (path : Links.Chain c (dataTag P) (dataTag Q) k X Y) : t.assign X = t.assign Y := by
  induction path with
  | refl => rfl
  | link i => exact t.pairs i
  | symm _ p => exact p.symm
  | trans _ _ p q => exact p.trans q
  | join u v l r lt =>
    rcases split t (vertex h g u) l with ⟨i,_,_,rfl,f,d⟩ | ⟨_,m,p⟩ <;>
      rcases split t (vertex h g v) r with ⟨j,_,_,rfl,f',d'⟩ | ⟨_,n,q⟩
    · have e := (app.inj (f.symm.trans f')).2
      rw [e] at d
      cases t.number (d.sound.trans d'.sound.symm)
      rfl
    · obtain ⟨_,_,e⟩ := boxed n q
      cases f.symm.trans e
    · obtain ⟨_,_,e⟩ := boxed m p
      cases f'.symm.trans e
    · exact exposed m n p q lt ih

include t in
theorem same {a b X Y R} (h : s.code X a) (g : s.code Y b) (l : Red (lab c X) R)
    (r : Red (lab c Y) R) : a = b := by
  have ih : Lower s c (nodes R) := by
    intro _ _ _ _ _ p q u v lt
    exact same p q u v
  have e := walk t h g ih (Links.extract l r)
  rwa [t.raw h,t.raw g] at e
termination_by nodes R

include t in
theorem reflect (h : s.code X a) (g : s.code Y b) (e : Beta (lab c X) (lab c Y)) :
    a = b := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact same t h g l r

include t in
theorem faithful : Beta (copy s c a) (copy s c b) ↔ a = b := by
  refine ⟨reflect t (s.valid _) (s.valid _),?_⟩
  rintro rfl
  exact .refl

end FrontierResearch.RepresentedActions.Read
