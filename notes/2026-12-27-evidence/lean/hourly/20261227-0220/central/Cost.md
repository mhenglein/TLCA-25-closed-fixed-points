# Cost.lean

Historical Lean input for hourly/20261227-0220/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
namespace H0220

-- Number of extra levels which one split may cost beyond the one matched input.
def step (p : Nat) := (p+7)/8 - 1
def slots (S n : Nat) := 2^S * 2^(n/2)
def cap (h d b p : Nat) := h+d+1+b*step p

-- The true trial index covers this many different caps.
theorem room {S n i p d : Nat} (bits : 5*S+4*p+11 ≤ n) (index : 2^n ≤ i+1)
    (hd : d ≤ p) :
    d+1+slots S n * step p + (p+7)/8 < i+2 := by
  have sm : step p ≤ p := by unfold step; omega
  have big : 1 ≤ slots S n := by
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have small : slots S n * 2^p * 4 ≤ 2^n := by
    unfold slots
    rw [← Nat.pow_add, ← Nat.pow_add, show 4=2^2 by decide, ← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have h1 := Nat.mul_le_mul_left (slots S n) sm
  have h2 := Nat.mul_le_mul_left (slots S n) (show p+1 ≤ 2^p from Nat.lt_two_pow_self)
  have h3 := Nat.mul_le_mul_right (p+1) big
  rw [Nat.one_mul] at h3
  have h4 := Nat.mul_le_mul_left (slots S n) (show p ≤ p+1 by omega)
  omega

theorem under {S n i p d h b : Nat} (bits : 5*S+4*p+11 ≤ n) (index : 2^n ≤ i+1)
    (hd : d ≤ p) (ib : b < slots S n) :
    cap h d b p + (p+7)/8 < h+i+2 := by
  have h0 := room bits index hd
  have h1 := Nat.mul_le_mul_right (step p) (Nat.le_of_lt ib)
  unfold cap
  omega

-- r is the earliest visible mismatch at a cap C. l is the length of its
-- particular reading. t is the number of openings at the FIRST split.
-- The two transfer premises are the one-position shift, for this cap
-- and for the next cap. No transport of an unrelated shortest reading.
theorem pressure {r l C p t h i next : Nat}
    (pos : 1 ≤ r) (covered : l ≤ C) (cost : t ≤ (p+7)/8)
    (gap : C + (p+7)/8 < h+i+2)
    (print : r=1 → h+i+2 ≤ l+t)
    (old : 1 < r → l+t ≤ C+1 → r ≤ r-1)
    (moved : 1 < r → l+t ≤ C+step p+1 → next ≤ r-1) :
    1 < r ∧ 2 ≤ t ∧ C < l+step p ∧ next < r := by
  have hr : r ≠ 1 := by intro eq; have := print eq; omega
  have hi : 1 < r := by omega
  specialize old hi
  specialize moved hi
  unfold step at *
  omega

def freq (z : Nat) (xs : List Nat) := xs.countP (fun n => n==z)
def total : Nat → List Nat → Nat
 | 0, _ => 0
 | k+1, xs => total k xs + freq k xs

theorem add (k a : Nat) (xs : List Nat) :
    total k (a::xs) = total k xs + if a < k then 1 else 0 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, total, ih, freq, List.countP_cons, freq]
    simp only [beq_iff_eq]
    split <;> split <;> split <;> omega

theorem size (k : Nat) (xs : List Nat) (ok : ∀ z ∈ xs, z < k) :
    total k xs = xs.length := by
  induction xs with
  | nil =>
    clear ok
    induction k with
    | zero => rfl
    | succ k ih => simp [total, ih, freq]
  | cons a xs ih =>
    have h := ok a (by simp)
    have h' := ih (fun z hz => ok z (by simp [hz]))
    simp [add,h,h']

theorem bounded (k lim : Nat) (xs : List Nat)
    (small : ∀ z, z < k → freq z xs ≤ lim) :
    total k xs ≤ k*lim := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun z hz => small z (by omega))) (small k (by omega))

theorem common (S n : Nat) (xs : List Nat) (len : xs.length = slots S n)
    (codes : ∀ z ∈ xs, z < 2^S) :
    ∃ z, z < 2^S ∧ 2^(n/2) ≤ freq z xs := by
  apply Classical.byContradiction
  intro no
  have h (z : Nat) (hz : z < 2^S) : freq z xs ≤ 2^(n/2)-1 := by
    have low : ¬ 2^(n/2) ≤ freq z xs := fun ge => no ⟨z,hz,ge⟩
    omega
  have sm := bounded _ _ xs h
  rw [size _ xs codes, len, slots] at sm
  have pos : 0 < 2^(n/2) := Nat.pow_pos (by decide)
  have := Nat.mul_lt_mul_of_pos_left (show 2^(n/2)-1 < 2^(n/2) by omega)
    (show 0 < 2^S from Nat.pow_pos (by decide))
  omega

-- Each earlier marker is a print from the other presentation.
-- Both projections must finish the prefix of 9 activations.
theorem conflict {h i C r l t steps : Nat}
    (c : C+2 < h+i+2) (lcap : l ≤ C) (deep : 2 ≤ r)
    (floorHit : h+i+1+r ≤ l+t)
    (serial : 8*t ≤ steps+7) :
    2 ≤ t ∧ 9 ≤ steps := by omega

#print axioms under
#print axioms pressure
#print axioms common
#print axioms conflict
end H0220

```
