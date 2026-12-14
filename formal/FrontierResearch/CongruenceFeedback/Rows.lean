import FrontierResearch.CongruenceFeedback.Systems

/-! With one unguarded coordinate, arbitrary positive return times and the full fixed count survive. -/
namespace FrontierResearch.CongruenceFeedback.Rows
open T RawChange.Ground Systems _root_.FrontierResearch.CongruenceFeedback.Guard
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (it Periodic itCongr times itAdd fst snd box fstBox sndBox boxCongr project)
variable {f : Closed → Closed}

def Row (G F : Closed) (f : Closed → Closed) :=
  ∀ X, Beta (G ·ₗ X) (box (F ·ₗ fst X) (f X))

theorem mapped (v : Row G F f) (n : Nat) (X : Closed) :
    Beta (fst (it G n X)) (it F n (fst X)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact (Beta.app (v _) .refl).trans ((fstBox _ _).trans (.app .refl ih))

theorem returns (v : Row G F f) (p : Beta (it G n X) X) : Beta (it F n (fst X)) (fst X) :=
  (mapped v _ _).symm.trans (.app p .refl)

theorem reflects (s : Contractive C) (v : Row G F f) (b : Guarded C f)
    (p : Periodic G X) (q : Periodic G Y) (e : Beta (fst X) (fst Y)) : Beta X Y := by
  obtain ⟨i,l⟩ := p
  obtain ⟨j,r⟩ := q
  have h := times l (j+1)
  have t := times r (i+1)
  rw [Nat.mul_comm] at t
  have w (n : Nat) : Layer C X Y (it G (n+1) X) (it G (n+1) Y) := by
    have m : Beta (fst (it G n X)) (fst (it G n Y)) :=
      (mapped v n X).trans ((itCongr .refl _ e).trans (mapped v n Y).symm)
    have a : Layer C X Y (f (it G n X)) (f (it G n Y)) := by
      refine propagateCalls (generated _) ?_ (b _ _)
      intro H
      apply close
      apply context (generated _) H
      clear m
      induction n with
      | zero => exact .add ⟨rfl,rfl⟩
      | succ n ih => exact context (generated _) G ih
    exact along (generated _) (boxEq (generated _) (.base (.app .refl m)) a)
      (v _).symm (v _).symm
  have a : (i+1)*(j+1) = ((i+1)*j+i)+1 := by rw [Nat.mul_succ,Nat.add_assoc]
  rw [a] at h t
  exact s _ _ (along (generated _) (w _) h t)

theorem period (s : Contractive C) (v : Row G F f) (b : Guarded C f)
    (p : Periodic G X) (n : Nat) : Beta (it G n X) X ↔ Beta (it F n (fst X)) (fst X) := by
  refine ⟨returns v,fun e => reflects s v b ?_ p ((mapped v _ _).trans e)⟩
  obtain ⟨k,l⟩ := p
  refine ⟨k,?_⟩
  rw [← itAdd,Nat.add_comm,itAdd]
  exact itCongr .refl _ l

def loop (G Z : Closed) (k : Nat) :=
  lam (snd (it (ren some G) (k+1) (box (ren some Z) (var none))))

def back (G Z : Closed) (k : Nat) := box Z (point (loop G Z k))

theorem right (G Z : Closed) (k : Nat) :
    Beta (snd (it G (k+1) (back G Z k))) (point (loop G Z k)) := by
  refine Beta.trans (Beta.symm ?_) (pointFixed (loop G Z k))
  apply Beta.trans .root
  rw [snd,sub,Injective.itSub,cancel,Injective.subBox,cancel]
  exact .refl

theorem over (v : Row G F f) (p : Beta (it F (k+1) Z) Z) :
    Beta (it G (k+1) (back G Z k)) (back G Z k) := by
  have r := right G Z k
  have l := (mapped v (k+1) (back G Z k)).trans ((itCongr .refl _ (fstBox _ _)).trans p)
  have a := v (it G k (back G Z k))
  exact a.trans (boxCongr
    ((fstBox _ _).symm.trans ((Beta.app a.symm .refl).trans l))
    ((sndBox _ _).symm.trans ((Beta.app a.symm .refl).trans r)))

theorem overUnique (s : Contractive C) (v : Row G F f) (b : Guarded C f)
    (p : Beta (it F (k+1) Z) Z) :
    ∃ X, Beta (it G (k+1) X) X ∧ Beta (fst X) Z ∧
      ∀ Y, Periodic G Y → Beta (fst Y) Z → Beta Y X :=
  ⟨_,over v p,fstBox _ _,fun _ t e =>
    reflects s v b t ⟨k,over v p⟩ (e.trans (fstBox _ _).symm)⟩

end FrontierResearch.CongruenceFeedback.Rows
