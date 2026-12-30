# private.lean

Historical Lean input for hourly/20261227-0121/transport. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

namespace Transport27

def ceil8 (q : Nat) : Nat := (q + 7) / 8

theorem q_le_8_ceil8_le_one {q : Nat} (hq : q ≤ 8) : ceil8 q ≤ 1 := by
  unfold ceil8
  omega

theorem d_le_one_of_q_le_8 {q d : Nat} (hq : q ≤ 8) (hd : d ≤ ceil8 q) : d ≤ 1 := by
  exact Nat.le_trans hd (q_le_8_ceil8_le_one hq)

theorem saturated_q_le_8 {q d : Nat} (hq : q ≤ 8)
    (hd : d = ceil8 q) : d ≤ 1 := by
  rw [hd]
  exact q_le_8_ceil8_le_one hq

#print axioms q_le_8_ceil8_le_one
#print axioms d_le_one_of_q_le_8
#print axioms saturated_q_le_8

end Transport27

```
