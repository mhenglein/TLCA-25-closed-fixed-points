# Turns.lean

Historical Lean input for coordinator/extra-site. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
/- S26-2040/C0. Does the one-field restart demand two true starts after
   every cut, including the cut before the last round, and does the first
   mismatch have to move strictly? The inputs about marked readings,
   the preserved prefix of the two rectangles and actual clocks are
   hypotheses. Separate check of the rotation counts in the control. -/
namespace Cut
set_option autoImplicit false

structure Display where
  stop : Nat
  depth : Nat
  starts : Nat

-- Height and stop position here include the k already-prescribed fields.
-- Only starts counts from the current cut onwards, for the next nine rounds.
def Bounds (L C k : Nat) (w : Display) : Prop :=
  k < w.stop ∧ w.stop ≤ w.depth ∧ w.depth ≤ C ∧ w.starts ≤ 2 ∧
  (w.stop = k+1 → k+L ≤ w.depth+w.starts)

def Drop (ok : Display → Prop) (C k : Nat) : Prop :=
  ∀ s, ok s → k+1 < s.stop → s.depth+s.starts ≤ C+1 →
    ∃ z, ok z ∧ z.stop < s.stop

def First (ok : Display → Prop) (a : Display) :=
  ok a ∧ ∀ z, ok z → a.stop ≤ z.stop

theorem two {L C k : Nat} {s : Display} {ok : Display → Prop}
    (cap : C+2 ≤ L) (bound : Bounds L C k s)
    (earliest : First ok s) (drop : Drop ok C k) :
    s.depth = C ∧ s.starts = 2 := by
  obtain ⟨sk,sd,dc,cost,price⟩ := bound
  by_cases a : s.stop = k+1
  · have := price a
    omega
  · have h : C+1 < s.depth+s.starts := by
      apply Nat.lt_of_not_ge
      intro q
      obtain ⟨z,hz,hf⟩ := drop s earliest.1 (by omega) (by omega)
      exact Nat.not_le.mpr hf (earliest.2 z hz)
    omega

-- Prepending the one actual round to a witness at the next cut leaves
-- its mismatch unchanged and cancels that round on the first strip.
theorem rises {L C k : Nat} {s t : Display} {a b : Display → Prop}
    (cap : C+2 ≤ L) (bounded : ∀ w, a w → Bounds L C k w)
    (left : First a s) (right : First b t) (drop : Drop a C k)
    (lift : ∀ w, b w → ∃ z, a z ∧ z.stop = w.stop ∧ z.starts ≤ 1) :
    s.stop < t.stop := by
  obtain ⟨z,hz,e,v⟩ := lift t right.1
  have b1 := left.2 z hz
  have n : s.stop ≠ z.stop := by
    intro eq
    have e1 : First a z := ⟨hz,fun v q => eq ▸ left.2 v q⟩
    have := (two cap (bounded z hz) e1 drop).2
    omega
  omega

theorem nCuts {L C N : Nat} {a : Nat → Display → Prop} {s : Nat → Display}
    (cap : C+2 ≤ L)
    (bounded : ∀ i, i ≤ N → ∀ w, a i w → Bounds L C (i/9) w)
    (first : ∀ i, i ≤ N → First (a i) (s i))
    (drop : ∀ i, i ≤ N → Drop (a i) C (i/9))
    (lift : ∀ i, i < N → ∀ w, a (i+1) w →
      ∃ z, a i z ∧ z.stop = w.stop ∧ z.starts ≤ 1) :
    ∀ j, j ≤ N → (s j).depth = C ∧ (s j).starts = 2 ∧
      (s 0).stop + j ≤ (s j).stop := by
  intro j hj
  have t := two cap (bounded j hj _ (first j hj).1) (first j hj) (drop j hj)
  refine ⟨t.1,t.2,?_⟩
  clear t
  induction j with
  | zero => omega
  | succ j ih =>
    have h : j ≤ N := by omega
    have z := rises cap (bounded j h) (first j h) (first (j+1) hj) (drop j h)
      (lift j (by omega))
    have := ih h
    omega

-- Pushing the witness from m+1 through the prefix.
theorem room {h i d C n m : Nat} (old : m = h+d) (c : C = h+i)
    (p : d+1 ≤ i) (length : n ≤ 8*(i-d-1)) :
    m+1 + (n+7)/8 ≤ C := by omega

-- Critical path. In nine rounds two starts force all nine supplies,
-- including the first one. Each entry counts at most one enabled move.
def pulses (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | k+1 => pulses f k + f k

theorem exact_pulse (f : Nat → Nat) (hf : ∀ n, f n ≤ 1)
    (k : Nat) : pulses f k ≤ k ∧ (k ≤ pulses f k → ∀ i, i < k → f i = 1) := by
  induction k with
  | zero => simp [pulses]
  | succ n ih =>
    have := hf n
    rw [pulses]
    constructor
    · omega
    intro h i hi
    by_cases v : i = n
    · rw [v]; omega
    exact ih.2 (by omega) i (by omega)

theorem noHole (f : Nat → Nat) (hf : ∀ n, f n ≤ 1) (twice : 9 ≤ pulses f 9) :
    ∀ j, j < 9 → f j = 1 :=
  (exact_pulse f hf 9).2 twice

-- Dormant countertest. State n, slot i (0..7), clocks before and after a turn.
def layers (n i : Nat) := n + (n+7-i)/8
def next (i : Nat) := (i+1)%8
theorem turn (n i : Nat) (hi : i < 8) :
    (i+9)%8 = next i ∧
    layers n i + (i+9)/8 = layers (n+1) (next i) := by
  unfold next layers
  by_cases h : i = 7 <;> omega
theorem vertical (n i : Nat) (hi : i < 8) :
    layers (n+1) i = layers n i + (if i = n%8 then 2 else 1) := by
  unfold layers
  split <;> omega
theorem rotate (n i : Nat) (hi : i < 8) :
    (i = n%8 ↔ next i = (n+1)%8) := by
  unfold next
  omega
theorem allWindows (t : Nat) (ht : t < 9) :
    ∃ i, i < 8 ∧ ∀ j, j < 9 → (i+t+j)%8 = j%8 := by
  exact ⟨(8-t)%8,by omega,by intro j hj;omega⟩
#print axioms nCuts
#print axioms noHole
#print axioms turn
#print axioms vertical
#print axioms rotate
#print axioms allWindows
end Cut


```
