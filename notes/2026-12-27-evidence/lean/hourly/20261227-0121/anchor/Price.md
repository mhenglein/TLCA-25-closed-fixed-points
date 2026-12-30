# Price.lean

Historical Lean input for hourly/20261227-0121/anchor. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
namespace H27

-- Charges count original letters, including those inside brackets.
-- Between the two s occurrences only the last interior contribution changes.
theorem terminal {L R : Nat → Nat} {C b u v w : Nat}
    (init : L 0 + R 0 ≤ C) (first : L 1 + R 1 ≤ C) (next : L 2 ≤ C)
    (left : ∀ j, L (j+2) = 4*(L (j+1) + R (j+1)) + u + v)
    (right : ∀ j, R (j+2) = 4*(L (j+1) + R (j+1)) + u + w)
    (gap : R 1 + v = L 1 + w)
    (last : ∀ j, b = j+1 → L j ≤ C) :
    L b + R b ≤ 27*C := by
  have pos : L 2 = 4*(L 1 + R 1) + u + v := left 0
  have bound (j : Nat) : R (j+1) ≤ L (j+1) + C := by
    cases j with
    | zero => change R 1 ≤ L 1 + C; omega
    | succ k =>
      change R (k+2) ≤ L (k+2) + C
      have l := left k
      have r := right k
      omega
  match b with
  | 0 => omega
  | 1 => omega
  | k+2 =>
    have prev := last (k+1) rfl
    have bd := bound k
    have l := left k
    have r := right k
    omega

def g : List Nat → Nat
 | [] => 1
 | a :: xs => (4*a+1)*g xs

theorem single (a : Nat) : (4*a+1)^3 ≤ 2^(5*a+2) := by
  induction a with
  | zero => decide
  | succ a ih =>
    match a with
    | 0 => decide
    | a+1 =>
      have h := Nat.pow_le_pow_left
        (show 4*(a+1+1)+1 ≤ (4*(a+1)+1)*2 by omega) 3
      rw [Nat.mul_pow] at h
      rw [show 5*(a+1+1)+2=5*(a+1)+2+5 by omega, Nat.pow_add]
      exact Nat.le_trans h (Nat.mul_le_mul ih (by decide))

theorem product (s : List Nat) : g s ^ 3 ≤ 2^(5*s.sum+2*s.length) := by
  induction s with
  | nil => simp [g]
  | cons a xs ih =>
    rw [g, Nat.mul_pow, List.sum_cons, List.length_cons,
      show 5*(a+xs.sum)+2*(xs.length+1) = (5*a+2)+(5*xs.sum+2*xs.length) by omega,
      Nat.pow_add]
    exact Nat.mul_le_mul (single a) ih

theorem raw (s : List Nat) : g s ≤ 2^(5*s.sum+2*s.length) := by
  have h : g s ≤ g s ^ 3 := by
    cases e : g s with
    | zero => decide
    | succ k => exact Nat.le_self_pow (by decide : 3 ≠ 0) _
  exact Nat.le_trans h (product s)

def cap (s t : List Nat) := max (g s ^ 3) (g t)

theorem indexPay {s t : List Nat} {n i p q a : Nat}
    (hp : s.length = p) (hq : t.length = q)
    (bits : 5*(s.sum+t.sum)+5*a+4*(p+q)+11 ≤ n)
    (index : 2^n ≤ i+1) :
    (16*cap s t)*(a+1)*(2*p+q+1) ≤ i := by
  have bd : cap s t ≤ 2^(5*(s.sum+t.sum)+2*(p+q)) := by
    unfold cap
    apply Nat.max_le.mpr
    constructor
    · exact Nat.le_trans (product s) (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.le_trans (raw t) (Nat.pow_le_pow_right (by decide) (by omega))
  have ih : 2*p+q+1 ≤ 2^(p+q+1) := by
    rw [Nat.pow_succ]
    have h : p+q < 2^(p+q) := Nat.lt_two_pow_self
    omega
  have hh := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (show 16 ≤ 2^4 by decide) bd)
      (show a+1 ≤ 2^a from Nat.lt_two_pow_self)) ih
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at hh
  have lt := Nat.lt_of_le_of_lt hh (Nat.pow_lt_pow_right (a:=2) (n:=n)
    (by decide) (by omega))
  omega

-- No upper cap on the number of starts b is needed once the last is charged.
theorem bill {s t : List Nat} {n i p q a J m : Nat}
    (hp : s.length = p) (hq : t.length = q)
    (bits : 5*(s.sum+t.sum)+5*a+4*(p+q)+11 ≤ n)
    (index : 2^n ≤ i+1)
    (words : 2*(J+1) ≤ 27*cap s t)
    (cut : m ≤ (J+1)*a) :
    m*(2*p+q) ≤ i := by
  have le : J+1 ≤ 16*cap s t := by omega
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans cut
    (Nat.mul_le_mul le (Nat.le_succ _))) (Nat.le_succ _)) (indexPay hp hq bits index)
#print axioms terminal
#print axioms indexPay
#print axioms bill
end H27

```
