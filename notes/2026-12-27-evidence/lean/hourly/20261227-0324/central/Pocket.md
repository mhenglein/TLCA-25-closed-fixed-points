# Pocket.lean

Historical Lean input for hourly/20261227-0324/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
-- Concatenate after the previous four stdin inputs, which also
-- provide Marker.many, Transfer.hostBound and Origin.count.
namespace Branch
open Transfer Origin

-- The marked root occurrences share one chosen route. Choose the permissible
-- source positions once. Each independent marked replay uses their cost
-- traces only. Omitted subterms can be replaced by a blank variable.
theorem oneRoute (k b : Nat) (f : Nat → Nat) (H : List (List Nat)) (cap : Nat)
    (strict : ∀ i j, i < j → j < k → f i < f j)
    (high : ∀ i, i < k → b < f i)
    (paid : ∀ i, i < k → ∃ (x y : Tree) (w : Lab) (l r : W),
      OK H x ∧ Star x y ∧ Has w y ∧ w.trace = l ++ (f i,true)::r ∧
      (∀ z ∈ costs r, z ≤ b))
    (route : H.length ≤ cap) : k ≤ cap :=
  Nat.le_trans (hostBound k b f strict high paid) route

-- p numbers a pre-step site and copies p counts its used descendants,
-- including the first copy. cold p is true when arbitrary duplication
-- of this site is charged, false at a protected site.
def used (copies : Nat → Nat) (p : Nat) := if copies p = 0 then 0 else 1
def openUnit (cold : Nat → Bool) (p : Nat) := if cold p then 1 else 0
def total (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | l+1 => total f l + f l

theorem transferCount (copies : Nat → Nat) (cold : Nat → Bool) (k n : Nat)
    (bound : ∀ p, p < n → copies p ≤ if cold p then k else 1) :
    total copies n ≤ total (used copies) n + (k-1)*total (openUnit cold) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    specialize ih (fun p hp => bound p (by omega))
    have step := bound n (by omega)
    rw [total,total,total,Nat.mul_add]
    unfold used openUnit at ih ⊢
    cases e : cold n <;> simp [e] at step ⊢ <;> split <;> omega

theorem localCost (n k after before o : Nat) (copies : Nat → Nat) (cold : Nat → Bool)
    (count : after = total copies n)
    (origin : total (used copies) n ≤ before)
    (sites : total (openUnit cold) n ≤ o)
    (bound : ∀ p, p < n → copies p ≤ if cold p then k else 1) :
    after ≤ before + (k-1)*o := by
  have up := transferCount copies cold k n bound
  have := Nat.mul_le_mul_left (k-1) sites
  omega

theorem chain (f price : Nat → Nat) (n : Nat)
    (step : ∀ j, j < n → f (j+1) ≤ f j + price j) :
    f n ≤ f 0 + total price n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    specialize ih (fun j hj => step j (by omega))
    rw [total]
    have := step n (by omega)
    omega

-- Distinct paths from x to u_(r−1) and from the submitted list
-- exterior to the exit. These are inequalities on the cost sums.
theorem both {n r i d old list left right : Nat}
    (gap : n+1 < r) (room : n+d < i)
    (oldLow : r-1 ≤ old) (listLow : i+r ≤ list+d+1)
    (oldUp : old ≤ n+left) (listUp : list ≤ n+right) :
    r-1-n ≤ left ∧ 0 < left ∧ r ≤ right ∧ i+r-1-d-n ≤ right := by
  omega

#print axioms oneRoute
#print axioms transferCount
#print axioms localCost
#print axioms chain
#print axioms both
end Branch

```
