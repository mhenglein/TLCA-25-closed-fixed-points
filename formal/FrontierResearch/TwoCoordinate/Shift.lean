import FrontierResearch.TwoCoordinate.Rings

/-! The two-coordinate shift on arbitrary inputs. If there is any
    proper two-cycle in the constructed family there are infinitely many,
    with a separate cycle for every closed class. -/
namespace FrontierResearch.TwoCoordinate.Shift
open T Stages Recurrence
open Injective (box fst snd boxCongr fstBox sndBox project it itCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {U V X Y Z A B F P Q R H : Closed} {i j n : Nat} {c : Stages.Data}
open Count (copy)
open Switch (op Good key)
open Control (trail controls)
open Rings (Full)

def shift (U : Closed) :=
  lam (box (snd (var none)) (w U ·ₗ fst (var none) ·ₗ snd (var none)))

theorem step (U X : Closed) :
    Beta (shift U ·ₗ X) (box (snd X) (U ·ₗ fst X ·ₗ snd X)) := by
  apply Beta.trans .root
  rw [subBox,sub,sub,w,cancel]
  exact .refl

theorem pair (U X Y : Closed) : Beta (shift U ·ₗ box X Y) (box Y (U ·ₗ X ·ₗ Y)) :=
  (step _ _).trans (boxCongr (sndBox _ _) (.app (.app .refl (fstBox _ _)) (sndBox _ _)))

theorem form (d : Beta (it (shift U) 2 X) X) : Beta X (box (fst X) (snd X)) := by
  have h := d.symm.trans (step U (shift U ·ₗ X))
  have f := (Beta.app h .refl).trans (fstBox _ _)
  have g := (Beta.app h .refl).trans (sndBox _ _)
  exact h.trans (boxCongr f.symm g.symm)

theorem both (d : Beta (it (shift U) 2 X) X) :
    Beta (U ·ₗ fst X ·ₗ snd X) (fst X) ∧ Beta (U ·ₗ snd X ·ₗ fst X) (snd X) := by
  have h := form d
  have p := (Beta.app (.refl (m := shift U)) (step U X)).trans (pair _ _ _)
  have q := project (p.symm.trans (d.trans h))
  exact ⟨q.1,(Beta.app .refl q.1.symm).trans q.2⟩

theorem stationary (U X : Closed) : Fixed (shift U) X ↔
    ∃ A, Beta (U ·ₗ A ·ₗ A) A ∧ Beta X (box A A) := by
  constructor
  · intro f
    have h := f.symm.trans (step _ _)
    have g := (Beta.app h .refl).trans (fstBox _ _)
    have k := (Beta.app h .refl).trans (sndBox _ _)
    exact ⟨_,(Beta.app (.app .refl g.symm) .refl).trans k.symm,h.trans (boxCongr .refl k.symm)⟩
  rintro ⟨A,a,e⟩
  exact (Spectrum.fixedCongr .refl e).mpr ((pair _ _ _).trans (boxCongr .refl a))

def Many (H : Closed) :=
  ∃ x y : Closed → Closed, (∀ Z, Beta (H ·ₗ x Z) (y Z) ∧ Beta (H ·ₗ y Z) (x Z)) ∧
    (∀ Z W, Beta (x Z) (x W) → Beta Z W) ∧ ∀ Z W, ¬Beta (x Z) (y W)

def old : Closed := lam (fst (snd (var none)))
def test (_ : Nat) := old

theorem read (x : Nat → Closed) (i : Nat) :
    Beta (controls 1 test x i) (x (PeriodAmplification.Packets.prev 1
      (PeriodAmplification.Packets.prev 1 i))) := by
  apply Beta.trans .root
  exact (Beta.app (sndBox _ _) .refl).trans (fstBox _ _)

theorem lift (h : Full U A 1) : Many (shift U) := by
  obtain ⟨x,d,_,g⟩ := h
  let z := x test
  refine ⟨fun t => box (z t 0) (z t 1),fun t => box (z t 1) (z t 0),?_,?_,?_⟩
  · intro t
    have a := (d test t).1 0 (by decide)
    have b := (d test t).1 1 (by decide)
    have e : Beta (U ·ₗ z t 0 ·ₗ z t 1) (z t 0) :=
      (Beta.app (.app .refl (read (z t) 0).symm) .refl).trans a
    have f : Beta (U ·ₗ z t 1 ·ₗ z t 0) (z t 1) :=
      (Beta.app (.app .refl (read (z t) 1).symm) .refl).trans b
    exact ⟨(pair _ _ _).trans (boxCongr .refl e),(pair _ _ _).trans (boxCongr .refl f)⟩
  · intro t u e
    exact (g test test t u 0 0 (by decide) (by decide) (project e).1).2
  intro t u e
  exact Nat.zero_ne_one (g test test t u 0 1 (by decide) (by decide) (project e).1).1

variable (b : Good c)
include b

theorem fixed (F X : Closed) :
    Fixed (shift (op c F)) X ↔ ∃ Z, copy F (key c) Z ∧ Beta X (box Z Z) := by
  rw [stationary]
  exact exists_congr fun Z => and_congr (Count.fixed b Z Z) Iff.rfl

theorem noExtra (g : ∀ A, Beta (it F 2 A) A → Fixed F A)
    (d : Beta (it (shift (op c F)) 2 X) X) : Fixed (shift (op c F)) X := by
  obtain ⟨a,h⟩ := both d
  let x : Nat → Closed := fun i => if i = 0 then fst X else snd X
  have e : Count.ring (op c F) 1 x x := by
    intro i u
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact a
    · exact h
  obtain ⟨A,f,k⟩ := (Count.all b (n := 1) g).mp e
  exact (fixed b _ _).mpr ⟨_,⟨A,f,.refl⟩,(form d).trans
    (boxCongr (k 0 (by decide)) (k 1 (by decide)))⟩

theorem amplify (p : Beta (it F 2 A) A) (a : ¬Fixed F A) :
    Many (shift (op c F)) := lift (Rings.full (n := 1) p b a)

theorem exampleSwap : Many (shift (op c Injective.swap)) := by
  obtain ⟨_,p,a⟩ := Injective.twoCycle
  exact amplify b p a

omit b in
theorem result : ∃ W K : Closed, ∀ F : Closed, ∃ U : Closed, Beta (W ·ₗ F) U ∧
    (∀ X, Fixed (shift U) X ↔ ∃ Z, copy F K Z ∧ Beta X (box Z Z)) ∧
    ((∀ A, Beta (it F 2 A) A → Fixed F A) →
      ∀ X, Beta (it (shift U) 2 X) X → Fixed (shift U) X) ∧
    ((∃ A, Beta (it F 2 A) A ∧ ¬Fixed F A) → Many (shift U)) := by
  obtain ⟨m,v⟩ := Switch.existsGood
  refine ⟨Switch.uniform m,key m,fun F => ⟨op m F,Switch.uniformAt _ _,
    fixed v _,fun g _ => noExtra v g,?_⟩⟩
  rintro ⟨_,p,a⟩
  exact amplify v p a

end FrontierResearch.TwoCoordinate.Shift
