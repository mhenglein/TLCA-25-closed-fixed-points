# charge.lean

Historical Lean input for direct/schedule. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
namespace D26

-- Number of applications in each of the p written left source trees.
def mass : List Nat → Nat
 | [] => 1
 | a :: xs => (4*a+1)*mass xs

theorem single (a : Nat) : (4*a+1)^2 ≤ 2^(5*a) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.mul_succ 5 a, Nat.pow_add]
    calc
      _ ≤ ((4*a+1)*5)^2 := Nat.pow_le_pow_left (by omega) _
      _ = (4*a+1)^2 * 5^2 := Nat.mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul ih (by decide)

theorem product (s : List Nat) : mass s ^ 2 ≤ 2^(5*s.sum) := by
  induction s with
  | nil => simp [mass]
  | cons a xs ih =>
    rw [mass, Nat.mul_pow, List.sum_cons, Nat.mul_add, Nat.pow_add]
    exact Nat.mul_le_mul (single a) ih

def width (s : List Nat) (a : Nat) := mass s ^ 2 * (a+1)
def factor (p q a : Nat) := 2^(4*a+3*(p+q)+9)

-- n counts the two unary headers, c,x, p+q sources and T.
theorem paid {s : List Nat} {n i p q a : Nat}
    (bits : 5*s.sum + 5*a + 4*(p+q) + 11 ≤ n)
    (index : 2^n ≤ i+1) :
    width s a * factor p q a * (2*p+q+1) ≤ i := by
  have hw : width s a ≤ 2^(5*s.sum+a) := by
    rw [width, Nat.pow_add]
    exact Nat.mul_le_mul (product s) (show a + 1 ≤ 2^a from Nat.lt_two_pow_self)
  have hc : 2*p+q+1 ≤ 2^(p+q+1) := by
    rw [Nat.pow_succ]
    have : p+q < 2^(p+q) := Nat.lt_two_pow_self
    omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul_right (factor p q a) hw) hc
  unfold factor at *
  rw [← Nat.pow_add, ← Nat.pow_add] at h
  have small := Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (a:=2) (n:=n)
    (by decide) (by omega))
  omega

theorem location {r p q i d t lost H : Nat}
    (hH : 1 ≤ H)
    (payment : H * (2*p+q+1) ≤ i)
    (hd : d ≤ p)
    (clock : 8*t+lost ≤ r*p+7)
    (floorHit : r+i+1 ≤ d+t) :
    8*H < r := by
  have hp := Nat.mul_le_mul_right p hH
  have h1 : p ≤ H*p := by simpa using hp
  have h2 := Nat.mul_le_mul_left H (show p+p ≤ 2*p+q+1 by omega)
  rw [Nat.mul_add] at h2
  apply Nat.lt_of_mul_lt_mul_right (a:=p)
  rw [Nat.mul_assoc]
  omega

theorem switchLower {s : List Nat} {n i p q a r d t lost : Nat}
    (bits : 5*s.sum + 5*a + 4*(p+q) + 11 ≤ n)
    (index : 2^n ≤ i+1) (hd : d ≤ p)
    (clock : 8*t+lost ≤ r*p+7)
    (floorHit : r+i+1 ≤ d+t) :
    8 * (width s a * factor p q a) < r := by
  have hpos : 0 < mass s := by
    clear bits
    induction s with
    | nil => decide
    | cons x xs ih => exact Nat.mul_pos (Nat.succ_pos _) ih
  apply location _ (paid bits index) hd clock floorHit
  exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hpos) (Nat.succ_pos _))
    (Nat.pow_pos (by decide : 0 < 2))

#print axioms D26.paid
#print axioms D26.switchLower
end D26

```
