import FrontierResearch.SlotReturns.Units

/-! Combine all positions in one closed program. Exactly one operation may act at a row. -/
namespace FrontierResearch.SlotReturns.Change
open T Factor Projection Slots SwapLabels Reset Program Mask Units
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {m : Nat → Closed} {l : List Closed} {t : Closed}

def signal (C t : Closed) (l : List Closed) (k i : Nat) (Q X : Closed) :=
  out C (gate C t (protect C l k i) Q X) (witness i)

def combine (C R t : Closed) (m : Nat → Closed) (l : List Closed) (k : Nat) : Nat → Exp
  | 0 => fun _ X => R ·ₗ X
  | i+1 => fun Q X => m i ·ₗ combine C R t m l k i Q X ·ₗ signal C t l k i Q X

theorem coded (C R t : Closed) (m : Nat → Closed) (l : List Closed) (k i : Nat) :
    Code (combine C R t m l k i) := by
  induction i with
  | zero => exact Program.apply (lit _) input
  | succ i ih =>
    exact Program.apply (Program.apply (lit _) ih)
      (data C (circuit _ _ _) (lit _))

theorem lands (d : Retracts C R) (u : ∀ i, UnitAt C (m i) (row C i)) :
    InRange C (combine C R t m l k i Q X) := by
  induction i with
  | zero => exact d.1 _
  | succ i ih => exact (u i).1 _ _ ih (onRange _ _ _)

theorem skip (r : Realizes n C) (d : Retracts C R) (u : ∀ i, UnitAt C (m i) (row C i))
    (h : Listed (protect C l k i) Q X) :
    Beta (combine C R t m l k (i+1) Q X) (combine C R t m l k i Q X) :=
  neutral (u i) (lands d u) (cong _ ((reset r).mpr h) .refl)

theorem agrees (r : Realizes n C) (d : Retracts C R) (u : ∀ i, UnitAt C (m i) (row C i))
    (h : Listed l Q X) : Beta (combine C R t m l k i Q X) (R ·ₗ X) := by
  induction i with
  | zero => exact .refl
  | succ i ih => exact (skip r d u (covers h _ _ _)).trans ih

theorem atRow (r : Realizes n C) (d : Retracts C R) (u : ∀ i, UnitAt C (m i) (row C i))
    (h : j < k) : Beta (combine C R t m l k i Q (row C j))
      (if j < i then signal C t l k j Q (row C j) else row C j) := by
  induction i with
  | zero => simp only [Nat.not_lt_zero,↓reduceIte]; exact d.2 _ (onRange _ _ _)
  | succ i ih =>
    by_cases e : j = i
    · subst i
      rw [if_pos (Nat.lt_succ_self _)]
      rw [if_neg (Nat.lt_irrefl _)] at ih
      exact Units.replace (u j) (onRange _ _ _) ih
    have p : j < i+1 ↔ j < i := by omega
    simp only [p]
    exact (skip r d u (other l Q C h e)).trans ih

end FrontierResearch.SlotReturns.Change
