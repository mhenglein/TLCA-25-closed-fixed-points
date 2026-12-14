import Init

/-! Finite words with two kinds of brackets. Only the number of brackets at
the current level enters a horizontal address. Height counts nesting. -/
namespace FrontierResearch.FirstUses.Labels
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

inductive W (A : Type) where
  | nil
  | atom : A → W A → W A
  | frame : Bool → W A → W A → W A

open W

def cat : W A → W A → W A
  | nil, v => v
  | atom a w, v => atom a (cat w v)
  | frame p u w, v => frame p u (cat w v)

def height : W A → Nat
  | nil => 0
  | atom _ w => height w
  | frame _ u w => max (height u + 1) (height w)

def width : W A → Nat
  | nil => 0
  | atom _ w => width w
  | frame _ _ w => width w + 1

def read : W A → Nat → Option (Bool × W A)
  | nil, _ => none
  | atom _ w, i => read w i
  | frame p u _, 0 => some (p,u)
  | frame _ _ w, i+1 => read w i

def subst (f : A → W B) : W A → W B
  | nil => nil
  | atom a w => cat (f a) (subst f w)
  | frame p u w => frame p (subst f u) (subst f w)

def Bounded (f : A → W B) (b : Nat) := ∀ a, height (f a) ≤ b

variable {u v w : W A} {f g : A → W B}

theorem heightCat (u v : W A) : height (cat u v) = max (height u) (height v) := by
  induction u with
  | nil => simp [cat, height]
  | atom a w ih => exact ih
  | frame p z w _ ih => simp only [cat, height, ih]; omega

theorem lower (f : A → W B) (w : W A) : height w ≤ height (subst f w) := by
  induction w with
  | nil => exact Nat.le_refl _
  | atom a w ih => simp only [subst, heightCat, height]; omega
  | frame p u w hu hw => simp only [subst, height]; omega

theorem upper (h : Bounded f b) (w : W A) : height (subst f w) ≤ height w + b := by
  induction w with
  | nil => exact Nat.zero_le _
  | atom a w ih =>
    have := h a
    simp only [subst, heightCat, height]
    omega
  | frame p u w hu hw => simp only [subst, height]; omega

theorem heightRead (e : read w i = some (s,u)) : height u + 1 ≤ height w := by
  induction w generalizing i with
  | nil => cases e
  | atom _ _ ih => exact ih e
  | frame p z w _ ih =>
    cases i with
    | zero =>
      simp only [read, Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.2]
      exact Nat.le_max_left _ _
    | succ i => exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

theorem readLt (e : read w i = some (s,u)) : i < width w := by
  induction w generalizing i with
  | nil => cases e
  | atom _ _ ih => exact ih e
  | frame p z w _ ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (ih e)

theorem right (u v : W A) (i : Nat) : read (cat u v) (width u + i) = read v i := by
  induction u with
  | nil => simp [cat, width]
  | atom _ _ ih => exact ih
  | frame p z w _ ih => rw [cat, width, Nat.succ_add, read, ih]

theorem left (v : W A) (h : i < width u) : read (cat u v) i = read u i := by
  induction u generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | atom _ _ ih => exact ih h
  | frame p z w _ ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

/-- Where the original bracket goes after replacing all the letters. -/
def place (f : A → W B) : W A → Nat → Nat
  | nil, i => i
  | atom a w, i => width (f a) + place f w i
  | frame _ _ _, 0 => 0
  | frame _ _ w, i+1 => place f w i + 1

theorem order (f : A → W B) (w : W A) (h : i < j) : place f w i < place f w j := by
  induction w generalizing i j with
  | nil => exact h
  | atom _ _ ih => exact Nat.add_lt_add_left (ih h) _
  | frame _ _ w _ ih =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ j =>
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ i => exact Nat.succ_lt_succ (ih (Nat.lt_of_succ_lt_succ h))

theorem image (f : A → W B) (e : read w i = some (s,u)) :
    read (subst f w) (place f w i) = some (s,subst f u) := by
  induction w generalizing i with
  | nil => cases e
  | atom a w ih => rw [subst, place, right]; exact ih e
  | frame p z w _ ih =>
    cases i with
    | zero =>
      simp only [read, Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.1, ← e.2]; rfl
    | succ i => exact ih e

theorem preimage {r : W B} (hf : Bounded f b)
    (e : read (subst f w) i = some (s,r)) (big : b < height r + 1) :
    ∃ j u, read w j = some (s,u) ∧ place f w j = i ∧ subst f u = r := by
  induction w generalizing i with
  | nil => cases e
  | atom a w ih =>
    rw [subst] at e
    by_cases h : i < width (f a)
    · rw [left _ h] at e
      exact False.elim (Nat.not_lt_of_le (Nat.le_trans (heightRead e) (hf a)) big)
    · have hi : i = width (f a) + (i - width (f a)) := by omega
      rw [hi, right] at e
      obtain ⟨j, u, he, hj, hu⟩ := ih e
      exact ⟨j, u, he, by rw [place, hj, ← hi], hu⟩
  | frame p z w _ ih =>
    cases i with
    | zero =>
      simp only [subst, read, Option.some.injEq, Prod.mk.injEq] at e
      exact ⟨0, z, by rw [← e.1]; rfl, rfl, e.2⟩
    | succ i =>
      obtain ⟨j, u, he, hj, hu⟩ := ih e
      exact ⟨j+1, u, he, congrArg Nat.succ hj, hu⟩

end FrontierResearch.FirstUses.Labels
