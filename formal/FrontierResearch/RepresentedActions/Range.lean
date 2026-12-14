import FrontierResearch.RepresentedActions.Cover
import FrontierResearch.Histories

/-! The first edge from a reader tag is a smaller join. An input reaching
    the encoded set already belongs to it. All other inputs cancel. -/
namespace FrontierResearch.RepresentedActions.Range
open T Stages Recurrence LiteralReturn Tags Cover
open Injective (box subBox boxCongr project it itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q : Closed} {c : Stages.Data} {i j k : Nat}

open Shorten (Smaller)
variable {s : System α} {a : α} (t : Tape s c)
def ToData (s : System α) (c : Stages.Data) (X R : Closed) :=
  ∃ Y b, s.code Y b ∧ Smaller X (lab c Y) R

include t in
theorem listed {k : LiteralReturn.Address} (d : Smaller (stepTag X) (program c k) R) :
    ToData s c X R := by
  obtain ⟨_,l,r,lt⟩ := d
  rcases LiteralReturn.Dispatch.stops (t.builds k) r with ⟨_,_,e,_⟩ | h
  · obtain ⟨_,_,f,_⟩ := boxRed l
    cases e.symm.trans f
  have q := t.stop k
  generalize t.print k = m at h q
  generalize t.assign (program c k) = a at q
  cases q <;> obtain ⟨e,p⟩ := joinBox l h <;> try contradiction
  exact ⟨_,_,by assumption,weaken p lt⟩

include t in
theorem route (ne : stepTag X ≠ box Y (witness j))
    (l : Red (J c (stepTag X)) R) (r : Red (J c (box Y (witness j))) R) :
    (1 = j ∧ Smaller X Y R) ∨ ToData s c X R := by
  obtain ⟨_,v,u,d⟩ := leave (Links.extract l r) ne
  cases v with
  | start => exact (u rfl).elim
  | stop =>
    obtain ⟨_,g,h,lt⟩ := d
    obtain ⟨e,w⟩ := joinBox g h
    exact .inl ⟨e,weaken w lt⟩
  | first k => exact .inr (listed t (k := (k,false)) d)
  | second k => exact .inr (listed t (k := (k,true)) d)

theorem tagsApart : stepTag X ≠ dataTag Y := by
  intro e
  have h : (1 : Nat) = 0 := witnessDistinct _ _ (by rw [(separateBox e).2]; exact .refl)
  contradiction

variable (m : Menu s c)
include m

theorem reached (h : ToData s c X R) : inside s c X := by
  obtain ⟨_,_,z,_,l,r,_⟩ := h
  exact ⟨_,l.sound.trans (r.sound.symm.trans (label m z))⟩

theorem backward (h : inside s c (action c ·ₗ X)) : inside s c X := by
  obtain ⟨a,e⟩ := h
  obtain ⟨_,l,r⟩ := churchRosser.mp ((unary c X).symm.trans e)
  rcases route m.toTape (Y := s.rep a) (j := 0) tagsApart l r with ⟨e,_⟩ | u
  · contradiction
  · exact reached m u

theorem forward (h : inside s c X) : inside s c (action c ·ₗ X) := by
  obtain ⟨_,e⟩ := h
  exact ⟨_,(Beta.app .refl e).trans (step m _)⟩

theorem along (k : Nat) (X : Closed) :
    inside s c (it (action c) k X) ↔ inside s c X := by
  induction k with
  | zero => rfl
  | succ k ih => exact (Iff.intro (backward m) (forward m)).trans ih

theorem component (h : Histories.Meet (action c) X Y) (p : inside s c Y) :
    inside s c X := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨_,g⟩ := (along m v _).mpr p
  exact (along m u _).mp ⟨_,e.trans g⟩

theorem cancelOutside (d : ¬inside s c X)
    (e : Beta (action c ·ₗ X) (action c ·ₗ Y)) : Beta X Y := by
  by_cases f : stepTag X = stepTag Y
  · rw [(separateBox f).1]
    exact .refl
  have ne := f
  obtain ⟨_,l,r⟩ := churchRosser.mp ((unary c X).symm.trans (e.trans (unary c Y)))
  rcases route m.toTape (j := 1) ne l r with ⟨_,_,g,h,_⟩ | u
  · exact g.sound.trans h.sound.symm
  · exact (d (reached m u)).elim

theorem preimage (X : Closed) (a : α) :
    Beta (action c ·ₗ X) (copy s c a) ↔ ∃ b, Beta X (copy s c b) ∧ s.step b = a := by
  constructor
  · intro h
    obtain ⟨b,l⟩ := backward m (X := X) ⟨a,h⟩
    exact ⟨b,l,(Cover.eq m).mp ((step m b).symm.trans ((Beta.app .refl l.symm).trans h))⟩
  · rintro ⟨b,l,rfl⟩
    exact (Beta.app .refl l).trans (step m b)

theorem injection (inj : ∀ a b, s.step a = s.step b → a = b) :
    Injective.OneToOne (action c) := by
  intro X Y e
  by_cases h : inside s c X
  · obtain ⟨a,p⟩ := h
    have k := (Beta.app (show Beta (action c) (action c) from .refl) p).trans (step m a)
    obtain ⟨b,q,r⟩ := (preimage m Y (s.step a)).mp (e.symm.trans k)
    cases inj _ _ r
    exact p.trans q.symm
  · exact cancelOutside m h e

end FrontierResearch.RepresentedActions.Range
