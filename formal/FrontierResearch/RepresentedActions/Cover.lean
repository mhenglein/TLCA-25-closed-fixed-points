import FrontierResearch.RepresentedActions.Read

/-! All requested rows are attained by actual links. No kernel hypothesis
    about the output operation is part of the presentation. -/
namespace FrontierResearch.RepresentedActions.Cover
open T Stages Recurrence LiteralReturn Tags
open Injective (box subBox boxCongr project it itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q : Closed} {c : Stages.Data} {i j k : Nat}

variable {s : System α} {a b : α}

/-- The first end realizes a prescribed call. Its partner is a data tag
    for the answer. Indices need not be unique. -/
structure Menu (s : System α) (c : Stages.Data) extends Tape s c where
  covers : ∀ {M a}, Printed s c M a →
    ∃ k, Beta M (entry c k) ∧ Beta (dataTag (s.rep a)) (twice c k)

variable (t : Menu s c)
include t

theorem present (h : Printed s c X a) : Beta (J c X) (copy s c a) := by
  obtain ⟨k,l,r⟩ := t.covers h
  have q : Beta (classifier c ·ₗ X) (classifier c ·ₗ dataTag (s.rep a)) :=
    (Beta.app .refl l).trans ((Links.realize c k).trans (.app .refl r.symm))
  have u : Beta (classifier c ·ₗ X) (J c X) := .root
  exact u.symm.trans (q.trans .root)

theorem label (h : s.code X a) : Beta (lab c X) (copy s c a) :=
  present t (.raw h)

theorem eq : Beta (copy s c a) (copy s c b) ↔ a = b :=
  Read.faithful t.toTape

theorem step (a : α) : Beta (action c ·ₗ copy s c a) (copy s c (s.step a)) :=
  (unary _ _).trans (present t (.next (s.valid a)))

theorem combine (a b : α) :
    Beta (binary c ·ₗ copy s c a ·ₗ copy s c b) (copy s c (s.combine a b)) :=
  (binaryAt _ _ _).trans (present t (.both (s.valid a) (s.valid b)))

def power (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => f (power f n x)

theorem iterate (n : Nat) (a : α) :
    Beta (it (action c) n (copy s c a)) (copy s c (power s.step n a)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [power,it]
    exact (Beta.app .refl ih).trans (step t _)

theorem periodic (n : Nat) (a : α) :
    Beta (it (action c) n (copy s c a)) (copy s c a) ↔ power s.step n a = a :=
  ⟨fun h => (eq t).mp ((iterate t n a).symm.trans h),
   fun h => (iterate t n a).trans ((eq t).mpr h)⟩

end FrontierResearch.RepresentedActions.Cover
