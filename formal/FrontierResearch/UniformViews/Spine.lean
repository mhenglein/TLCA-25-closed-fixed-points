import FrontierResearch.VisibleRecursion.Dilation
import FrontierResearch.OpenLabels.Wait

/-! The number of arguments supplied to an open head can be measured with closed inputs. -/
namespace FrontierResearch.UniformViews.Spine
open T Factor BohmView BohmSeed Bohm Probes VisibleRecursion Dilation OpenLabels.Wait
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m p q : T A} {x y : A} {k j n : Nat}
variable {F S H X Y Z : Closed}

inductive Stack (r : T A) : Nat → T A → Prop where
  | nil : Stack r 0 r
  | push {i : Nat} {a b : T A} : Stack r i a → Stack r (i+1) (a ·ₗ b)

def pad (X : Closed) : Nat → Closed
  | 0 => X
  | i+1 => const (pad X i)

def Shows (X : Closed) := ∃ b, Red X (lam b)

theorem transfer (a : Beta X Y) (h : Shows X) : Shows Y := by
  obtain ⟨b,r⟩ := h
  obtain ⟨_,u,v⟩ := churchRosser.mp (a.symm.trans r.sound)
  obtain ⟨_,e,h⟩ := WeakHead.factor v
  cases e with
  | refl => cases h; exact ⟨_,u⟩
  | step f _ => cases f

theorem beta (a : Beta X Y) : Shows X ↔ Shows Y := ⟨transfer a,transfer a.symm⟩

theorem omega : Zero omegaTerm := by
  intro b u
  cases omegaControl.2.1 _ u

theorem Stack.instantiate (a : Stack m k p) (s : A → T B) :
    Stack (sub s m) k (sub s p) := by
  induction a with
  | nil => exact .nil
  | push _ ih => exact .push ih

theorem Stack.drop (a : Stack (pad X k) k Y) : Beta Y X := by
  induction k generalizing X Y with
  | zero => cases a; exact .refl
  | succ k ih =>
    cases a with
    | push d => exact (Beta.app (ih (X := const X) (by
        have eq (i : Nat) : pad (const X) i = const (pad X i) := by
          induction i with
          | zero => rfl
          | succ i t => rw [pad,t,pad]
        rw [eq]
        exact d)) .refl).trans (constApply _ _)

theorem less (d : k ≤ j) (a : Stack (pad X j) k Y) : Beta Y (pad X (j-k)) := by
  have e (i : Nat) : pad (pad X (j-k)) i = pad X (j-k+i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pad,ih]; rfl
  have h := e k
  rw [Nat.sub_add_cancel d] at h
  rw [← h] at a
  exact a.drop

theorem over (d : j ≤ k) (a : Stack (pad omegaTerm j) k Y) : Zero Y := by
  induction k generalizing Y with
  | zero =>
    have e : j = 0 := by omega
    subst j; cases a; exact omega
  | succ k ih =>
    by_cases e : j = k+1
    · subst j
      intro b r
      obtain ⟨_,t⟩ := transfer a.drop ⟨b,r⟩
      exact omega _ t
    cases a with
    | push g => exact slotZero (ih (by omega) g) _

theorem meter (a : Stack (pad omegaTerm j) k Y) : Shows Y ↔ k < j := by
  constructor
  · rintro ⟨_,r⟩
    exact Nat.lt_of_not_ge (fun b => over b a _ r)
  intro b
  apply (beta (less (Nat.le_of_lt b) a)).mpr
  have e : j-k = j-k-1+1 := by omega
  rw [e,pad]
  exact ⟨_,.refl⟩

end FrontierResearch.UniformViews.Spine
