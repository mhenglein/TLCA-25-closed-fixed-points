# Marker.lean

Historical Lean input for hourly/20261227-0220/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
-- Append to Cost.lean for a single stdin input.
namespace Marker
open H0220
-- Project to the top-level R entries of a node word, by binder charge.
def lastHeavy (b : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun c z => if b < z then z else c) 0

theorem light {b : Nat} {xs : List Nat} (h : ∀ z ∈ xs, z ≤ b) (c : Nat) :
    xs.foldl (fun a z => if b < z then z else a) c = c := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have i := h x (by simp)
    simp only [List.foldl_cons, if_neg (by omega : ¬ b < x)]
    exact ih (fun z hz => h z (by simp [hz]))

-- The word at the endpoint persists as a whole subword. No matter
-- where the preimage occurrence is inside it, its right part is light.
theorem decode {b m : Nat} {left right : List Nat}
    (big : b < m) (small : ∀ z ∈ right, z ≤ b) :
    lastHeavy b (left ++ (m :: right)) = m := by
  simp only [lastHeavy, List.foldl_append, List.foldl_cons, if_pos big]
  exact light small m

-- One decodable word per site, arbitrary accidental matches elsewhere.
theorem many (k : Nat) (f : Nat → Nat) (xs : List Nat)
    (strict : ∀ i j, i < j → j < k → f i < f j)
    (cover : ∀ i, i < k → f i ∈ xs) :
    k ≤ xs.length := by
  induction k generalizing xs with
  | zero => omega
  | succ k ih =>
    have old : ∀ i, i < k → f i ∈ xs.erase (f k) := by
      intro i hi
      have ne : f i ≠ f k := Nat.ne_of_lt (strict i k hi (by omega))
      exact (List.mem_erase_of_ne ne).mpr (cover i (by omega))
    have low := ih (xs.erase (f k)) (fun i j a b => strict i j a (by omega)) old
    have mem := cover k (by omega)
    rw [List.length_erase_of_mem mem] at low
    have nz := List.length_pos_of_mem mem
    omega

theorem size (k b : Nat) (f : Nat → Nat) (hosts : List (List Nat))
    (strict : ∀ i j, i < j → j < k → f i < f j)
    (high : ∀ i, i < k → b < f i)
    (origin : ∀ i, i < k → ∃ l r, l ++ (f i :: r) ∈ hosts ∧ ∀ z ∈ r, z ≤ b) :
    k ≤ hosts.length := by
  have cov : ∀ i, i < k → f i ∈ hosts.map (lastHeavy b) := by
    intro i hi
    obtain ⟨l,r,hm,hl⟩ := origin i hi
    exact List.mem_map.mpr ⟨_,hm,decode (high i hi) hl⟩
  simpa using many k f _ strict cov

theorem far {r p h i d t l S n : Nat} (bits : 5*S+4*p+11 ≤ n) (index : 2^n ≤ i+1)
    (hd : d ≤ p) (budget : 9 ≤ p) (print : h+i+1+r ≤ l+t)
    (depth : l ≤ h+d+1) (clock : 8*t ≤ r*p+7) :
    slots S n < r := by
  have room' := room bits index hd
  apply Nat.lt_of_not_ge
  intro small
  have cap := Nat.mul_le_mul_right (step p) small
  have round := Nat.mul_le_mul_left r (show p ≤ 8*(step p + 1) by unfold step; omega)
  rw [← Nat.mul_assoc,Nat.mul_comm r 8,Nat.mul_assoc,Nat.mul_add,Nat.mul_one] at round
  omega

theorem window {n S : Nat} (hn : 10 ≤ n) : n < slots S n := by
  have aux (m : Nat) (hl : 5 ≤ m) : 2*m+1 < 2^m := by
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k=4
      · subst k; decide
      · specialize ih (by omega)
        rw [Nat.pow_succ]
        omega
  have low := aux (n/2) (by omega)
  have := Nat.mul_le_mul_right (2^(n/2)) (show 1 ≤ 2^S from Nat.pow_pos (by decide))
  unfold slots
  omega

#print axioms decode
#print axioms size
#print axioms far
#print axioms window
end Marker

```
