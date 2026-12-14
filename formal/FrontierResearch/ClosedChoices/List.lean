import FrontierResearch.ClosedChoices.Peel
import FrontierResearch.JointImages.Test

/-! Enumerate both tests with no bound on either period. The paired list
    prints applications to the operator containing this very list. -/
namespace FrontierResearch.ClosedChoices.List
open T WeakHead Stages Choices Peel Histories
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C X Y Z R : Closed} {p q : Stages.Body}

open OpenLabels.Wait (Zero)
open ZeroReturn.Sequence (appendTest cancelBoth)
open Injective (Periodic it itAdd)
open Canonical (tie outer inner run expose)

theorem periodIff (z : Zero C) (x : Closed) :
    Periodic C x ↔ Repeats C x := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨0,i,by rw [Nat.zero_add]; exact h.symm⟩
  rintro ⟨i,j,h⟩
  rw [Nat.add_comm, itAdd] at h
  refine ⟨j,?_⟩
  induction i with
  | zero => exact h.symm
  | succ _ ih => exact ih (cancelBoth z z h).2

theorem periodSearch (z : Zero C) : Search (Periodic C) := by
  have h : Periodic C = Repeats C := funext fun x => propext (periodIff z x)
  rw [h]
  exact repeatSearch comparison _

theorem search : Search Pass :=
  ZeroReturn.Interpolation.bothTest (appendTest (periodSearch inert) _)
    (appendTest (periodSearch (OpenLabels.Wait.slotZero inert _)) _)

def Covers (m : Stages.Data) :=
  (∀ k, Pass (entry m k)) ∧ (∀ k, Beta (twice m k) (entry m 0)) ∧
  ∀ y, Pass y → ∃ k, Beta (entry m k) y

theorem get : ∃ m, Covers m :=
  JointImages.Block.menu search (fun h => stable h) defaultPass

def tied (m : Stages.Data) := tie m.e m.s m.d m.t

theorem unchanged (m : Stages.Data) (i : Nat) :
    Stages.index (tied m) i = Stages.index m i := by
  induction i with
  | zero => rfl
  | succ _ ih => rw [Stages.index,Stages.index,ih]; rfl

theorem first (m : Stages.Data) (k : Nat) :
    Path (entry (tied m) k) (entry m k ·ₗ outer (tied m)) := by
  rw [entry,unchanged]
  exact run _ _ _ _ _

theorem partner (m : Stages.Data) (k : Nat) :
    Path (twice (tied m) k) (twice m k ·ₗ outer (tied m)) := by
  rw [twice,unchanged]
  exact run _ _ _ _ _

variable {m : Stages.Data}

theorem covered (a : Covers m) (h : Pass Y) :
    ∃ k, Beta (entry (tied m) k) (Y ·ₗ outer (tied m)) := by
  obtain ⟨k,t⟩ := a.2.2 Y h
  exact ⟨k,(first m k).red.sound.trans (.app t .refl)⟩

theorem paired (a : Covers m) (h : Pass Y) :
    Beta (outer (tied m) ·ₗ (Y ·ₗ outer (tied m)))
      (outer (tied m) ·ₗ entry (tied m) 0) := by
  obtain ⟨k,l⟩ := covered a h
  let c := tied m
  have g : Beta (inner c (entry c k)) (inner c (twice c k)) :=
    Beta.root.symm.trans ((Links.realize c k).trans .root)
  have r : Beta (twice c k) (entry c 0) :=
    (partner m k).red.sound.trans ((Beta.app (a.2.1 k) .refl).trans (first m 0).red.sound.symm)
  apply (Beta.app .refl l.symm).trans
  apply (expose c _).par.sound.trans
  apply (Beta.lam (Beta.app .refl (Factor.weaken g some))).trans
  exact (expose c _).par.sound.symm.trans (.app .refl r)

/-- Coverage is used on the tail. No fixedness at the new
    specialization is assumed. -/
theorem agrees (a : Covers m) (h : Pass Y) :
    Beta (Y ·ₗ outer (tied m)) (outer (tied m) ·ₗ entry (tied m) 0) := by
  obtain ⟨q,w,d⟩ := Peel.peel (toBody h)
  let c := outer (tied m)
  have k : Beta (Y ·ₗ c) (c ·ₗ sub (plug c) q) := by
    simpa only [call,sub,cancel,fresh,plug] using (Canonical.pathSub w (plug c)).red.sound
  exact k.trans ((Beta.app .refl Beta.root.symm).trans (paired a (toTerm d)))

theorem fixed (a : Covers m) (h : Pass Y) :
    Fixed (outer (tied m)) (Y ·ₗ outer (tied m)) :=
  (paired a h).trans (agrees a h).symm

theorem same (a : Covers m) (h : Pass Y) :
    Beta (Y ·ₗ outer (tied m)) (Stages.Y ·ₗ outer (tied m)) :=
  (agrees a h).trans (agrees a defaultPass).symm

end FrontierResearch.ClosedChoices.List
