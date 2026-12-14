import FrontierResearch.RepresentedActions.Choice

/-! Every iterate of every replacement of the action is subject to the
    same obstruction. The time and the replacement may depend on the input. -/
namespace FrontierResearch.RepresentedActions.Delay
open T Stages Recurrence LiteralReturn Tags Cover Choice Trial Histories DeedBox.Missed
open Injective (box subBox boxCongr project it itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q : Closed} {c : Stages.Data} {i j k : Nat}

open ZeroReturn.Probes (compose comp)
open ZeroReturn.Sequence (Universal)
variable {s : System α} {t : α → α} {W U : Closed} {S : Closed → Prop}

def restore (W U : Closed) : Nat → Closed
  | 0 => ident
  | n+1 => compose U (compose (restore W U n) W)

theorem restoreAt (W U : Closed) (n : Nat) (X : Closed) :
    Beta (restore W U (n+1) ·ₗ X) (U ·ₗ (restore W U n ·ₗ (W ·ₗ X))) :=
  (comp _ _ _).trans (.app .refl (comp _ _ _))

def Preserves (S : Closed → Prop) (W : Closed) := ∀ X, S X → S (W ·ₗ X)

theorem restores (v : Preserves S W) (g : ∀ X, S X → Beta (U ·ₗ (W ·ₗ X)) X)
    (n : Nat) : Fixes S (restore W U n) := by
  induction n with
  | zero => exact identity S
  | succ n ih =>
    intro X x
    exact (restoreAt _ _ _ _).trans ((Beta.app .refl (ih _ (v _ x))).trans (g _ x))

theorem entered (h : ClosedUnder S) (v : Preserves S U) (d : S (it W k X)) :
    S (restore W U k ·ₗ X) := by
  induction k generalizing X with
  | zero => exact h (identFixed _).symm d
  | succ k ih =>
    rw [Nat.add_comm,Injective.itAdd] at d
    exact h (restoreAt _ _ _ _).symm (v _ (ih d))

def Correct (s : System α) (c : Stages.Data) (W : Closed) :=
  ∀ a, Beta (W ·ₗ copy s c a) (copy s c (s.step a))

def Reversible (s : System α) := ∃ q, ∀ a, s.combine q (s.step a) = a

def Basin (s : System α) (c : Stages.Data) (X : Closed) :=
  ∃ W k, Correct s c W ∧ inside s c (it W k X)

variable (m : Menu s c) (rev : Reversible s)
include m rev

theorem reaches (b : Basin s c X) : Reach (inside s c) X := by
  obtain ⟨W,k,f,d⟩ := b
  obtain ⟨q,h⟩ := rev
  let U := binary c ·ₗ copy s c q
  have v : Preserves (inside s c) W := by
    rintro _ ⟨a,e⟩
    exact ⟨_,(Beta.app .refl e).trans (f a)⟩
  have u : Preserves (inside s c) U := by
    rintro _ ⟨a,e⟩
    exact ⟨_,(Beta.app .refl e).trans (combine m q a)⟩
  have inv : ∀ X, inside s c X → Beta (U ·ₗ (W ·ₗ X)) X := by
    rintro _ ⟨a,e⟩
    exact (Beta.app .refl ((Beta.app .refl e).trans (f a))).trans
      ((combine m q _).trans (((Cover.eq m).mpr (h _)).trans e.symm))
  exact ⟨_,restores v inv k,entered (insideClosed _ _) u d⟩

variable (p : Test s c t)
include p

theorem covered : ∃ B, Search B ∧ ClosedUnder B ∧ (∃ z, ¬B z) ∧
    ∀ X, Basin s c X → B X := by
  obtain ⟨B,v,d,k,h⟩ := small m p
  exact ⟨B,v,d,k,fun _ x => h _ (reaches m rev x)⟩

theorem uniform {w : Nat → Closed} (u : Universal w) :
    ∃ N, ∀ i ≥ N, ¬ Basin s c (w i) := by
  obtain ⟨n,h⟩ := Barrier.tail (small m p) u
  exact ⟨n,fun i j b => h i j (reaches m rev b)⟩

omit m rev p in
theorem follows (a : α) (f : Correct s c W) (k : Nat) :
    Beta (it W k (copy s c a)) (copy s c (Cover.power s.step k a)) := by
  induction k with
  | zero => exact .refl
  | succ n ih => exact (Beta.app .refl ih).trans (f _)

omit m rev p in
theorem along (f : Correct s c W) (d : inside s c X) (k : Nat) :
    inside s c (it W k X) := by
  obtain ⟨a,e⟩ := d
  exact ⟨_,(itCongr .refl _ e).trans (follows a f _)⟩

end FrontierResearch.RepresentedActions.Delay
