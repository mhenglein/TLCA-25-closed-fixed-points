# opening.lean

Historical Lean input for direct/schedule. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
namespace D26

-- Constants collect interior positions, including any decorations.
structure Offsets where
  headX : Nat
  nextX : Nat
  intoM : Nat
  intoDvar : Nat
  returnD : Nat
  intoR : Nat
  intoS : Nat
  leftS : Nat
  rightS : Nat

def child (c : Offsets) (l r : Nat) : Nat × Nat :=
  let b := l+r+c.headX
  let second := l+r+c.nextX
  let m := b+c.intoM
  let d := m+c.intoDvar
  let j := d+d+c.returnD
  let firstDiscard := j+c.intoR
  let s := firstDiscard+b+c.intoS
  (s+second+c.leftS,s+second+c.rightS)

theorem exactPrice (c : Offsets) (l r : Nat) :
    (child c l r).1 = 4*(l+r)+(child c 0 0).1 ∧
    (child c l r).2 = 4*(l+r)+(child c 0 0).2 ∧
    (child c l r).1+(child c l r).2 =
       8*(l+r)+(child c 0 0).1+(child c 0 0).2 := by
  simp only [child]
  omega

theorem growth (L R : Nat → Nat) (hl : 1 ≤ L 0) (hr : 1 ≤ R 0)
    (chain : ∀ n, ∃ c, (L (n+1), R (n+1)) = child c (L n) (R n)) (n : Nat) :
    8^n ≤ L n ∧ 8^n ≤ R n := by
  induction n with
  | zero => exact ⟨hl,hr⟩
  | succ n ih =>
    obtain ⟨c,eq⟩ := chain n
    have x := exactPrice c (L n) (R n)
    rw [← eq] at x
    simp only [Nat.pow_succ] at x ⊢
    omega

-- This uses the residual projection and clock as hypotheses.
theorem lineage {j r t i d G : Nat} (M : Nat → Nat)
    (base : M 0 ≤ G) (fit : G < 8^(i-d+1)) (hd : d ≤ i)
    (len : j < r) (floorHit : r+i+1 ≤ d+t) (cost : 8^(t-1) ≤ M j) :
    ∃ k, k < j ∧ 8*M k < M (k+1) := by
  apply Classical.byContradiction
  intro no
  have cap (k : Nat) (hk : k ≤ j) : M k ≤ 8^k * G := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      have step : M (k+1) ≤ 8*M k := by
        apply Nat.le_of_not_gt
        intro h
        exact no ⟨k,hk,h⟩
      rw [Nat.pow_succ',Nat.mul_assoc]
      exact Nat.le_trans step (Nat.mul_le_mul_left 8 (ih (by omega)))
  have strict := Nat.mul_lt_mul_of_pos_left fit (Nat.pow_pos (by decide : 0 < 8) (n:=j))
  rw [← Nat.pow_add] at strict
  have contra := Nat.pow_le_pow_right (by decide : 0 < 8)
    (show j+(i-d+1) ≤ t-1 by omega)
  exact (Nat.not_lt_of_ge (Nat.le_trans contra (Nat.le_trans cost (cap j (Nat.le_refl j))))) strict
#print axioms exactPrice
#print axioms growth
#print axioms lineage
end D26

```
