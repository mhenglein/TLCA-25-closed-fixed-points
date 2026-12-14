import FrontierResearch.TwoCoordinate.Control

/-! The count for every finite cyclic system. The same phase and
    parameter are recovered even across two control tables. -/
namespace FrontierResearch.TwoCoordinate.Rings
open T Stages Recurrence
open Injective (box fst snd boxCongr fstBox sndBox project it itCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {U V X Y Z A B F P Q R H : Closed} {i j n : Nat} {c : Stages.Data}
open PeriodAmplification.Packets (stream prev tail get valueStep shifted stack stackSub)
open Switch (op Good key)
open Count (ring copy)
open Control (program controls)

def solves (U : Closed) (n : Nat) (t x : Nat → Closed) :=
  ring U n (controls n t x) x

def family (c : Stages.Data) (F A : Closed) (n : Nat) (t : Nat → Closed) (Z : Closed) :=
  Cells.phase c F (program t n) (F ·ₗ A) n Z

def label (c : Stages.Data) (F A : Closed) (n : Nat) (t : Nat → Closed) (i : Nat) :=
  let H := Cells.build c (op c F) (program t n)
  let B := F ·ₗ A
  lam (w H ·ₗ stack (w F) (w B) (w (Stages.Y : Closed) ·ₗ lam
    (box (box (w (w (it F n B))) (box (BohmSeed.tag 1) (var (some none))))
      (stack (w (w F)) (w (w B)) (var none) n))) i)

theorem labelAt (c : Stages.Data) (F A : Closed) (n : Nat) (t : Nat → Closed) (i : Nat) (Z : Closed) :
    Beta (label c F A n t i ·ₗ Z) (family c F A n t Z i) := by
  apply Beta.trans .root
  simp only [sub,subBox,w,stackSub,BohmSeed.tagSub,BohmSeed.shift,cancel,up,plug]
  exact .refl

variable {t u : Nat → Closed} (p : Beta (it F (n+1) A) A)
include p

theorem rotate : Beta (it F (n+1) (F ·ₗ A)) (F ·ₗ A) := by
  change Beta (it F (n+1) (it F 1 A)) _
  rw [← Injective.itAdd,Nat.add_comm 1,Injective.itAdd]
  exact .app .refl p

theorem solve (c : Stages.Data) (t : Nat → Closed) (Z : Closed) :
    solves (op c F) n t (family c F A n t Z) := by
  intro i h
  apply Cells.advance (tail F (F ·ₗ A) n Z i) _ (Control.call t h _)
  exact (valueStep (rotate p) _).trans (get _ _ _ _ _).symm

theorem atZero (c : Stages.Data) (t : Nat → Closed) (Z : Closed) :
    Beta (fst (family c F A n t Z 0)) A := by
  apply (Cells.value _ _ _ _).trans
  apply (get _ _ _ _ _).trans
  change Beta (it F n (it F 1 A)) _
  rw [← Injective.itAdd,Nat.add_comm 1]
  exact p

variable (b : Good c) (a : ¬Fixed F A)
include b a

theorem recover (v : i ≤ n) (w : j ≤ n)
    (e : Beta (family c F A n t X i) (family c F A n u Y j)) : i = j ∧ Beta X Y := by
  have g : ¬Fixed F (F ·ₗ A) := by
    intro f
    have d := Tail.fixedIter f n
    change Beta (it F n (it F 1 A)) _ at d
    rw [← Injective.itAdd,Nat.add_comm 1] at d
    exact a (d.symm.trans p)
  exact Cells.distinct b (rotate p) g v w e

def Full (U A : Closed) (n : Nat) :=
  ∃ x : (Nat → Closed) → Closed → Nat → Closed,
    (∀ t Z, solves U n t (x t Z) ∧ Beta (fst (x t Z 0)) A) ∧
    (∀ t i, ∃ H : Closed, ∀ Z, Beta (H ·ₗ Z) (x t Z i)) ∧
    ∀ t u X Y i j, i ≤ n → j ≤ n → Beta (x t X i) (x u Y j) → i = j ∧ Beta X Y

theorem full : Full (op c F) A n :=
  ⟨family c F A n,fun t Z => ⟨solve p c t Z,atZero p c t Z⟩,
    fun t i => ⟨_,labelAt c F A n t i⟩,fun _ _ _ _ _ _ => recover p b a⟩

omit p a b in
theorem uniform :
    ∃ W K : Closed, ∀ F : Closed, ∃ U : Closed, Beta (W ·ₗ F) U ∧
      (∀ P Q X Y, Beta (U ·ₗ P ·ₗ X) (U ·ₗ Q ·ₗ Y) ↔
        Beta X Y ∧ (Beta P Q ∨ copy F K X)) ∧
      (∀ P X, Fixed (U ·ₗ P) X ↔ copy F K X) ∧
      (∀ n t x, ring U n t x → Beta (it F (n+1) (fst (x 0))) (fst (x 0))) ∧
      (∀ n, (∀ A, Beta (it F (n+1) A) A → Fixed F A) → ∀ t x,
        ring U n t x ↔ ∃ A, Fixed F A ∧ ∀ i, i ≤ n → Beta (x i) (box A K)) ∧
      ∀ n A, Beta (it F (n+1) A) A → ¬Fixed F A → Full U A n := by
  obtain ⟨c,b⟩ := Switch.existsGood
  exact ⟨Switch.uniform c,key c,fun F =>
    ⟨op c F,Switch.uniformAt c F,Count.cancel b,Count.fixed b,
      fun _ _ _ => Count.returns,fun _ d _ _ => Count.all b d,fun _ _ h g => full h b g⟩⟩

end FrontierResearch.TwoCoordinate.Rings
