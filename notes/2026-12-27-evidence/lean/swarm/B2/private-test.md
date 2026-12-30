# private-test.lean

Historical Lean input for swarm/B2. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Directed.Budget
open FrontierResearch FrontierResearch.T FrontierResearch.Directed.Budget
namespace B2
-- Actual scoped pair. The old payload can even mention the pair binder.
theorem pairSlot {A : Type} {k x : T (Option A)} {endTerm : T A} {n : Nat}
    (h : Rounds n (lam (app (app (var none) k) x)) endTerm) :
    ∃ k' x', endTerm = lam (app (app (var none) k') x') ∧
      Rounds n k k' ∧ Rounds n x x' := by
  generalize eq0 : (lam (app (app (var none) k) x) : T A) = start at h
  induction h generalizing k x with
  | done => cases eq0; exact ⟨_,_,rfl,.done,.done⟩
  | more a _ ih =>
    subst_vars
    cases a with
    | lam b =>
      cases b with
      | app c d =>
        cases c with
        | app e f =>
          cases e
          obtain ⟨k',x',eq,hk,hx⟩ := ih rfl
          exact ⟨k',x',eq,.more f hk,.more d hx⟩

-- t starts in r splits. Lost rounds only concern this chain.
theorem switchCost {p r t i d lost : Nat}
    (price : 8*t + lost ≤ r*p + 7)
    (floorHit : r+i+1 ≤ d+t) :
    8*r + 8*i + 1 + lost ≤ r*p + 8*d := by omega

theorem nine {r t i d lost : Nat}
    (price : 8*t + lost ≤ r*9 + 7)
    (floorHit : r+i+1 ≤ d+t) (earliest : r+8*d ≤ 8*i+1) :
    lost = 0 ∧ r+8*d = 8*i+1 ∧ d+t = r+i+1 := by omega

theorem squareCharge (a : Nat) : (4*a+1)^2 ≤ 2^(5*a) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.mul_succ 5 a, Nat.pow_add]
    have h : 4*(a+1)+1 ≤ (4*a+1)*5 := by omega
    calc
      _ ≤ ((4*a+1)*5)^2 := Nat.pow_le_pow_left h 2
      _ = (4*a+1)^2 * 5^2 := Nat.mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul ih (by decide)
#print axioms pairSlot
#print axioms switchCost
#print axioms nine
#print axioms squareCharge
-- Lower bounds on letter counts, discarding other positive contributions.
theorem nextHalf {l r bm supply mi ml md dj dr ds left right : Nat}
    (b : l+r ≤ bm) (u : l+r ≤ supply) (a : bm ≤ mi)
    (c : mi ≤ ml) (d : ml ≤ md) (e : md ≤ dj)
    (f : dj ≤ dr) (g : dr ≤ ds)
    (h : ds+supply ≤ left) (k : ds+supply ≤ right) :
    2*(l+r) ≤ left ∧ 2*(l+r) ≤ right ∧ 4*(l+r) ≤ left+right := by omega

theorem noSmallLineage {j r t i d P : Nat} (M : Nat → Nat)
    (base : M 0 ≤ P) (fit : P < 4^(i-d+1)) (hd : d ≤ i)
    (len : j < r) (floorHit : r+i+1 ≤ d+t) (cost : 4^(t-1) ≤ M j)
    (slow : ∀ k, k < j → M (k+1) ≤ 4*M k) : False := by
  have cap (k : Nat) (hk : k ≤ j) : M k ≤ 4^k * P := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      calc
        _ ≤ 4*M k := slow k hk
        _ ≤ 4*(4^k*P) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by rw [Nat.pow_succ', Nat.mul_assoc]
  have low : 4^j * 4^(i-d+1) ≤ M j := by
    rw [← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) cost
  exact Nat.not_lt_of_ge (Nat.le_trans low (cap j (by omega)))
    (Nat.mul_lt_mul_of_pos_left fit (Nat.pow_pos (by decide)))
#print axioms nextHalf
#print axioms noSmallLineage
end B2

```
