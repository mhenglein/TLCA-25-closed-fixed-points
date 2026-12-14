import FrontierResearch.AnchorRows.Table
import FrontierResearch.TwoImages.Separate
import FrontierResearch.Canonical

/-! A unary action and a binary operation on the same encoded data. A print
    is the exposed tag itself. The reductions of the selector are handled separately. -/
namespace FrontierResearch.RepresentedActions.Tags
open T Stages Recurrence LiteralReturn
open Injective (box subBox boxCongr project it itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q : Closed} {c : Stages.Data} {i j k : Nat}

structure System (α : Type) where
  code : Closed → α → Prop
  rep : α → Closed
  valid : ∀ a, code (rep a) a
  unique : ∀ {a b X Y}, code X a → code Y b → Beta X Y → a = b
  step : α → α
  combine : α → α → α

def dataTag (X : Closed) := box X (witness 0)
def stepTag (X : Closed) := box X (witness 1)
def pairTag (X Y : Closed) := box (box X Y) (witness 2)
def lab (c : Stages.Data) (X : Closed) := J c (dataTag X)
def copy (s : System α) (c : Stages.Data) (x : α) := lab c (s.rep x)
def inside (s : System α) (c : Stages.Data) (X : Closed) := ∃ a, Beta X (copy s c a)
def action (c : Stages.Data) := LiteralReturn.op c 1
def binary (c : Stages.Data) : Closed :=
  lam (lam (ren some (ren some (classifier c)) ·ₗ
    box (box (var (some none)) (var none)) (BohmSeed.tag 2)))

theorem unary (c : Stages.Data) (X : Closed) :
    Beta (action c ·ₗ X) (J c (stepTag X)) := applyOp _ _ _

theorem binaryAt (c : Stages.Data) (X Y : Closed) :
    Beta (binary c ·ₗ X ·ₗ Y) (J c (pairTag X Y)) := by
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [sub,subBox,BohmSeed.tagSub,BohmSeed.shift,up,cancel,plug]
  exact .root

theorem congrJ (c : Stages.Data) (h : Beta X Y) : Beta (J c X) (J c Y) :=
  (Beta.root (m := lam (body c)) (n := X)).symm.trans ((Beta.app .refl h).trans .root)

inductive Printed (s : System α) (c : Stages.Data) : Closed → α → Prop where
  | raw {X x} : s.code X x → Printed s c (dataTag X) x
  | next {X x} : s.code X x → Printed s c (stepTag (lab c X)) (s.step x)
  | both {X Y x y} : s.code X x → s.code Y y →
      Printed s c (pairTag (lab c X) (lab c Y)) (s.combine x y)

structure Tape (s : System α) (c : Stages.Data) where
  assign : Closed → α
  raw : ∀ {X x}, s.code X x → assign (dataTag X) = x
  number : ∀ {i j}, Beta (last c i) (last c j) → i = j
  pairs : ∀ k, assign (entry c k) = assign (twice c k)
  print : LiteralReturn.Address → Closed
  stop : ∀ i, Printed s c (print i) (assign (program c i))
  builds : ∀ i, LiteralReturn.Dispatch.Builds c i (print i)

variable {s : System α} {a b : α}

theorem boxed (h : Printed s c X a) (l : Red X P) : ∃ u v, P = box u v := by
  cases h <;> obtain ⟨_,_,u,_⟩ := boxRed l <;> exact ⟨_,_,u⟩

def Lower (s : System α) (c : Stages.Data) (n : Nat) : Prop :=
  ∀ {a b X Y P}, s.code X a → s.code Y b → Red (lab c X) P → Red (lab c Y) P →
      nodes P < n → a = b

theorem exposed (h : Printed s c X a) (g : Printed s c Y b)
    (l : Red X P) (r : Red Y P) (lt : nodes P < k) (ih : Lower s c k) : a = b := by
  cases h <;> cases g <;> obtain ⟨e,_,u,v,w⟩ := joinBox l r <;> try contradiction
  · exact s.unique (by assumption) (by assumption) (u.sound.trans v.sound.symm)
  · exact congrArg s.step (ih (by assumption) (by assumption) u v (Nat.lt_trans w lt))
  · obtain ⟨_,p,q,t⟩ := TwoClasses.Return.boxSmaller u v
    obtain ⟨_,p',q',t'⟩ := TwoImages.Separate.rightBox u v
    exact congr (congrArg s.combine
      (ih (by assumption) (by assumption) p q (Nat.lt_trans t (Nat.lt_trans w lt))))
      (ih (by assumption) (by assumption) p' q' (Nat.lt_trans t' (Nat.lt_trans w lt)))

end FrontierResearch.RepresentedActions.Tags
