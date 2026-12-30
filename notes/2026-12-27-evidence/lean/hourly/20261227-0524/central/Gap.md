# Gap.lean

Historical Lean input for hourly/20261227-0524/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace PaidTail
-- Accepted T codes start with 10. base is the first shortlex rank
-- for the fixed prefix through the last marked source. cap is 2^(bits(T)-2).
theorem separated {lo hi loBase hiBase loVal hiVal a b v w : Nat}
    (l : lo=loBase+2*2^a+loVal)
    (h : hi=hiBase+2*2^b+hiVal)
    (part : loBase+4*2^a ≤ hiBase)
    (small : loVal<2^a)
    (rank : v+hi ≤ w+lo) :
    v+2^a+2*2^b < w := by omega

theorem increase (a : Nat) : a<2^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.pow_succ]
    omega

-- old prefix of length W-v lasting to the written endpoint is impossible.
theorem preload {v W a b : Nat} (gap : v+2^a+2*2^b < W)
    (printed : W ≤ v+a) : False := by
  have := increase a
  omega

theorem earlier {w i h other a b : Nat}
    (gap : w+2^a+2*2^b < i)
    (minimum : h+i ≤ other+w) :
    h+2^a+2*2^b < other := by omega

theorem later {w i h other a b delta D : Nat}
    (gap : i+2^a+2*2^b < w)
    (actual : D+w+other ≤ h+i+delta) :
    D+other+2^a+2*2^b < h+delta := by omega

#print axioms separated
#print axioms preload
#print axioms earlier
#print axioms later
end PaidTail

```
