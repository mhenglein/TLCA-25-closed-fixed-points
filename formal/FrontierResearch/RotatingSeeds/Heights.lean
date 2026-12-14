import FrontierResearch.RotatingSeeds.Tracks

/-! Height calculation after a join with the literal rotating program.
The n-th slot receives the very same input as slot zero. -/
namespace FrontierResearch.RotatingSeeds.Heights
set_option autoImplicit false

structure Flow (n : Nat) (h : Nat → Nat → Nat) : Prop where
  rotate : ∀ t r, r < n → h (t+1) r = max (h t (r+1)) (h t 0 + (r+1))
  last : ∀ t, h (t+1) n = h (t+1) 0

variable {n : Nat} {h : Nat → Nat → Nat}

theorem grow (p : 0 < n) (s : Flow n h) (t : Nat) : h t 0 + 1 ≤ h (t+1) 0 := by
  rw [s.rotate t 0 p]
  exact Nat.le_max_right ..

theorem bound (p : 0 < n) (s : Flow n h) (d r t : Nat)
    (b : d+r = n) : h (t+1+d) r ≤ h (t+1+d) 0 + r := by
  induction d generalizing r with
  | zero =>
    have : r = n := by omega
    subst r
    rw [Nat.add_zero, s.last]
    omega
  | succ d ih =>
    have a := ih (r+1) (by omega)
    have g := grow p s (t+1+d)
    rw [← Nat.add_assoc, s.rotate (t+1+d) r (by omega)]
    omega

theorem unit (p : 0 < n) (s : Flow n h) (t : Nat) (b : n ≤ t) :
    h (t+1) 0 = h t 0 + 1 := by
  have a := bound p s (n-1) 1 (t-n) (by omega)
  rw [show t-n+1+(n-1) = t by omega] at a
  rw [s.rotate t 0 p]
  exact Nat.max_eq_right a

theorem exactRate (p : 0 < n) (s : Flow n h) (k : Nat) :
    h (n+k) 0 = h n 0 + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, unit p s _ (by omega), ih, Nat.add_assoc]

end FrontierResearch.RotatingSeeds.Heights
