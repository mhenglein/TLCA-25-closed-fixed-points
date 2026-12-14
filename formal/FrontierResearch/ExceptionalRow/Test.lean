import FrontierResearch.CongruenceFeedback.Readers
import FrontierResearch.JointImages.Main

/-! Fix the accepting value before choosing the predicate. The only distinguished block tests an equation. -/
namespace FrontierResearch.ExceptionalRow.Test
open T RawChange.Ground CongruenceFeedback _root_.FrontierResearch.CongruenceFeedback.Guard RepresentedActions TestPair
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box fst snd fstBox sndBox boxCongr)

def ok (x : Closed) := Beta (fst x) (snd x)
def same (x y : Closed) := Beta x y ∨ (ok x ∧ ok y)

theorem test {f : Expr} (h : Code f) : Find fun x y => ok (f x y) :=
  TestPair.eq (app h (lit _)) (app h (lit _))

theorem search : Find same :=
  Alarm.union (TestPair.eq first second) (both (test first) (test second))

theorem move (e : Beta x y) (p : ok x) : ok y :=
  (Beta.app e.symm .refl).trans (p.trans (.app e .refl))

theorem eqv : Partition.Equiv same := by
  constructor
  · exact Or.inl
  · exact fun e => e.imp Beta.symm And.symm
  · rintro x y z (a|⟨a,b⟩) (c|⟨c,d⟩)
    · exact .inl (a.trans c)
    · exact .inr ⟨move a.symm c,d⟩
    · exact .inr ⟨a,move c b⟩
    · exact .inr ⟨a,d⟩

def key (J : Closed) := J ·ₗ box ident ident

def Good (J : Closed) :=
  Contractive J ∧ ∀ x y, Beta (J ·ₗ box x y) (key J) ↔ Beta x y

theorem obtainGood : ∃ J, Good J := by
  obtain ⟨J,h,p⟩ := Kernel.given search eqv
  have a (x y : Closed) : ok (box x y) ↔ Beta x y :=
    JointImages.Test.iffOf (fstBox _ _) (sndBox _ _)
  have b := (a ident ident).mpr .refl
  refine ⟨J,p,fun x y => ⟨fun v => (a x y).mp ?_,fun v =>
    (h _ _).mpr (.inr ⟨(a _ _).mpr v,b⟩)⟩⟩
  exact ((h _ _).mp v).elim (fun e => move e.symm b) And.left

end FrontierResearch.ExceptionalRow.Test
