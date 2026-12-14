import FrontierResearch.TwoCoordinate.Switch
import FrontierResearch.PeriodAmplification.Packets

/-! First count all closed stationary returns. Controls at different
    phases are arbitrary and can even have been chosen after the states. -/
namespace FrontierResearch.TwoCoordinate.Count
open T Stages Recurrence
open Injective (box fst snd boxCongr fstBox sndBox project it itCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {U V X Y Z A B F P Q R H : Closed} {i j n : Nat} {c : Stages.Data}
open Paths (can same edge more follow)
open Switch
open PeriodAmplification.Packets (prev)

def copy (F K X : Closed) := ∃ A, Fixed F A ∧ Beta X (box A K)

def ring (U : Closed) (n : Nat) (t x : Nat → Closed) :=
  ∀ i, i ≤ n → Beta (U ·ₗ t i ·ₗ x (prev n i)) (x i)

theorem walk {t x : Nat → Closed} (h : ring U n t x) (u : i ≤ n) : can U (x 0) (x i) := by
  induction i with
  | zero => exact same _ .refl
  | succ i ih => exact more (ih (by omega)) (t (i+1)) (h (i+1) u)

theorem positions {t x : Nat → Closed} (h : ring (op c F) n t x) (u : i ≤ n) :
    Beta (fst (x i)) (it F i (fst (x 0))) := by
  induction i with
  | zero => exact .refl
  | succ i ih =>
    exact (Beta.app (h _ u).symm .refl).trans
      ((first _ _ _ _).trans (.app .refl (ih (by omega))))

theorem returns {t x : Nat → Closed} (h : ring (op c F) n t x) :
    Beta (it F (n+1) (fst (x 0))) (fst (x 0)) :=
  (Beta.app .refl (positions h (Nat.le_refl _)).symm).trans
    ((first c F (t 0) (x n)).symm.trans (.app (h 0 (Nat.zero_le _)) .refl))

/-- Get the second component by a fixed point *before* claiming the edge
    is in the block. Neither acceptance nor the key is assumed here. -/
theorem liftAt (c : Stages.Data) (P : Closed) (a : Fixed F A) :
    ∃ X, Fixed (op c F ·ₗ P) X ∧ Beta (fst X) A := by
  let g := lam (w (classifier c) ·ₗ raw (w (op c F)) (w P) (box (w A) (var none)))
  let r := point g
  have s : Beta (g ·ₗ r) (classifier c ·ₗ raw (op c F) P (box A r)) := by
    apply Beta.trans .root
    simp only [raw,w,sub,subBox,cancel,plug]
    exact .refl
  exact ⟨box A r,(step _ _ _ _).trans (boxCongr ((Beta.app .refl (fstBox _ _)).trans a)
    (s.symm.trans (pointFixed g))),fstBox _ _⟩

variable (b : Good c)
include b

theorem fixedCopy (P : Closed) (a : Fixed F A) :
    Fixed (op c F ·ₗ P) (box A (key c)) := by
  obtain ⟨X,h,e⟩ := liftAt c P a
  have d := (Spectrum.fixedCongr .refl e).mpr a
  have q := (closedPath b d (P := P) (same _ h)).trans (boxCongr e .refl)
  exact (Spectrum.fixedCongr .refl q).mp h

theorem fixed (P X : Closed) : Fixed (op c F ·ₗ P) X ↔ copy F (key c) X := by
  constructor
  · intro h
    have d : Fixed F (fst X) := (first c F P X).symm.trans (.app h .refl)
    exact ⟨_,d,closedPath b d (P := P) (same _ h)⟩
  · rintro ⟨A,a,e⟩
    exact (Spectrum.fixedCongr .refl e).mpr (fixedCopy b P a)

theorem collapse (g : Paths.accept (raw (op c F) P X)) : Fixed (op c F ·ₗ P) X := by
  obtain ⟨d,h⟩ := (accepted _ _ _ _).mp g
  exact (puts b d h).trans (closedPath b d h).symm

theorem cancel (P Q X Y : Closed) :
    Beta (op c F ·ₗ P ·ₗ X) (op c F ·ₗ Q ·ₗ Y) ↔
      Beta X Y ∧ (Beta P Q ∨ copy F (key c) X) := by
  constructor
  · intro e
    have g := (project ((step _ _ _ _).symm.trans (e.trans (step _ _ _ _)))).2
    rcases Switch.split b g with u|⟨h,k⟩
    · exact ⟨(project u).2,.inl (project (project u).1).2⟩
    · exact ⟨(collapse b h).symm.trans (e.trans (collapse b k)),.inr ((fixed b _ _).mp (collapse b h))⟩
  · rintro ⟨e,q|d⟩
    · exact .app (.app .refl q) e
    exact ((fixed b _ _).mpr d).trans
      (((fixed b Q _).mpr d).symm.trans (.app .refl e))

theorem stationary {t x : Nat → Closed} (h : ring (op c F) n t x)
    (a : Fixed F (fst (x 0))) :
    ∀ i, i ≤ n → Beta (x i) (box (fst (x 0)) (key c)) := by
  have k : Fixed F (fst (x n)) :=
    (Spectrum.fixedCongr .refl (projection a (walk h (Nat.le_refl _)))).mpr a
  have f := puts b k (P := t 0)
    (follow (same _ (h 0 (Nat.zero_le _))) (walk h (Nat.le_refl _)))
  intro i u
  induction i with
  | zero => exact (h 0 (Nat.zero_le _)).symm.trans (f.trans
      (boxCongr (projection a (walk h (Nat.le_refl _))) .refl))
  | succ i ih =>
    exact (h _ u).symm.trans ((Beta.app .refl (ih (by omega))).trans (fixedCopy b _ a))

theorem all {t x : Nat → Closed} (noTurn : ∀ A, Beta (it F (n+1) A) A → Fixed F A) :
    ring (op c F) n t x ↔
      ∃ A, Fixed F A ∧ ∀ i, i ≤ n → Beta (x i) (box A (key c)) := by
  constructor
  · intro h
    have a := noTurn _ (returns h)
    exact ⟨_,a,stationary b h a⟩
  · rintro ⟨A,a,d⟩ i u
    exact (Beta.app .refl (d _ (PeriodAmplification.Packets.inRange _ u))).trans
      ((fixedCopy b _ a).trans (d i u).symm)

end FrontierResearch.TwoCoordinate.Count
