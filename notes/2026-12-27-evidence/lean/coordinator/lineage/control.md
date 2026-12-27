# control.lean

Historical Lean input for coordinator/lineage. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
namespace FrontierResearch.Lineage
open T
def dup : Closed := lam (app (var none) (var none))
theorem copies {r s : Closed} (e : Par r s) :
    Par (app dup r) (app dup s) ∧ Par (app dup r) (app r r) ∧
    Par (app dup s) (app s s) ∧ Par (app r r) (app s s) ∧
    Par (app r r) (app r s) ∧ Par (app r r) (app s r) := by
  have fire (x : Closed) : Par (app dup x) (app x x) :=
    Par.root (m := app (var none) (var none)) (.refl _) (.refl x)
  exact ⟨.app (.refl _) e,fire r,fire s,.app e e,.app (.refl _) e,.app e (.refl _)⟩
def product : List Nat → Nat
 | [] => 1
 | a :: xs => (4*a+1)*product xs
theorem single (a : Nat) : (4*a+1)^2 ≤ 2^(5*a) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.mul_succ 5, Nat.pow_add]
    have w : 4*(a+1)+1 ≤ (4*a+1)*5 := by omega
    calc
      _ ≤ ((4*a+1)*5)^2 := Nat.pow_le_pow_left w 2
      _ = (4*a+1)^2 * 5^2 := Nat.mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul ih (by decide)
theorem bound (xs : List Nat) : product xs ^ 2 ≤ 2^(5*xs.sum) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    rw [product,Nat.mul_pow,List.sum_cons,Nat.mul_add,Nat.pow_add]
    exact Nat.mul_le_mul (single a) ih
theorem small (a : Nat) : a+1 ≤ 2^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ]; omega
theorem gate (xs : List Nat) (a p q n i m j : Nat)
    (len : 5*xs.sum + 5*a + p + q + 5 ≤ n) (idx : 2^n ≤ i+1)
    (width : m ≤ product xs ^ 2 * a) (cost : j ≤ (m+1)*(2*p+q)+1) :
    ¬ j > i+2*p+q+1 := by
  have endp : a ≤ 2^(5*a) := by have := small (5*a); omega
  have bill : 2*p+q ≤ 2^(p+q+1) := by
    rw [Nat.pow_succ]
    have := small (p+q)
    omega
  have pay := Nat.mul_le_mul (Nat.le_trans width (Nat.mul_le_mul (bound xs) endp)) bill
  rw [← Nat.pow_add, ← Nat.pow_add] at pay
  have lt : 2^(5*xs.sum+5*a+(p+q+1)) < (2:Nat)^n :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.add_mul, Nat.one_mul] at cost
  omega
#print axioms copies
#print axioms gate
end FrontierResearch.Lineage

```
