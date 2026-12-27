# Phase.lean

Historical Lean input for hourly/20261227-0324/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Nine

-- d is full path length including the outer R. s is the desired
-- starting phase measured from after this R. Track backwards.
def credit (s d : Nat) : Nat := ((s+1)%8 + 8 - d%8) % 8

def hit (s d' a b : Nat) : Nat :=
  if a = 9 ∧ b = 0 ∧ d' % 8 = (s + 1) % 8 then 1 else 0

theorem step (d d' a b s : Nat) (size : a ≤ 9)
    (loss : d + b = d' + a) :
    d + credit s d ≤ d' + credit s d' + 8 + 8 * hit s d' a b := by
  have aligned (l : Nat) : ∃ n : Nat, l + credit s l = (s+1)%8 + 8*n := by
    refine ⟨l/8+1-(((s+1)%8+8-l%8)/8), ?_⟩
    unfold credit
    omega
  obtain ⟨x,hx⟩ := aligned d
  obtain ⟨y,hy⟩ := aligned d'
  have hi (l : Nat) : credit s l ≤ 7 := by unfold credit; omega
  have he : credit s d' = 0 → d' % 8 = (s+1)%8 := by
    unfold credit; omega
  have hh := hi d
  unfold hit
  split <;> omega

inductive Walk (cut s : Nat) : Nat → Nat → Nat → Prop
 | stop {k d} : d ≤ cut → Walk cut s k d 0
 | move {d d' a b k c} : a ≤ 9 → d + b = d' + a →
     Walk cut s k d' c → Walk cut s (k+1) d (c + hit s d' a b)

theorem count {s cut k d c : Nat} (h : Walk cut s k d c) :
    d + credit s d ≤ cut + 7 + 8*k + 8*c := by
  induction h with
  | stop small => unfold credit; omega
  | @move d d' a b k c size loss _ ih =>
    have := step d d' a b s size loss
    omega

theorem frequency {s q r t i delta c : Nat}
    (walk : Walk (9+q+1) s (r-1) (1+8*(t-1)) c)
    (pos : 1 ≤ r) (starts : i+r ≤ t+delta) :
    (8*(i-delta) - (9+q)) / 8 ≤ c := by
  have := count walk
  omega
#print axioms step
#print axioms frequency
end Nine

```
