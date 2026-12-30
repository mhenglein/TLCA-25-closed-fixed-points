# cut2.lean

Historical Lean input for coordinator/cuts-review. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
/- Does cancellation of the first a rounds leave room for the original
   one-edge restart on every witness, without a new partial-block floor?
   These are Nat consequences only. The floor, spacing, and availability
   of a shorter witness (here negated by minimality) are inputs. -/
namespace R3
set_option autoImplicit false

theorem reach {m C L a l r T : Nat}
    (cap : C+2 ≤ L) (low : m+1 ≤ C) (cut : a ≤ 8*(C-m-1))
    (initial : l ≤ m+1) (floor : r+L ≤ l+T+1)
    (clock : 8*T ≤ 9*r+7) :
    l+(a+7)/8 ≤ C ∧ a+1 ≤ r := by omega

theorem space {C L a l r T : Nat} (cap : C+2 ≤ L) (depth : l ≤ C)
    (floor : r+L ≤ l+T+1) (clock : 8*T ≤ (9*r-a)+7) :
    a+1+8*(L-2-C) ≤ r ∧ a ≤ 9*(r-1) ∧ a+9 ≤ 9*r := by omega

theorem force {C L a l r T b : Nat} (cap : C+2 ≤ L) (depth : l ≤ C)
    (floor : r+L ≤ l+T+1) (clock : 8*T ≤ (9*r-a)+7)
    (firstNine : b ≤ 2) (sameEnd : a+9 = 9*r → T = b)
    (restart : 1 < r → a ≤ 9*(r-1) → l+b-1 ≤ C → False) :
    l = C ∧ b = 2 := by
  obtain ⟨_, room, _⟩ := space cap depth floor clock
  by_cases h : 1 < r
  · have bad : ¬ (l+b-1 ≤ C) := restart h room
    omega
  · have := sameEnd (by omega)
    omega

#print reach
#check space
#check force
#print axioms reach
#print axioms space
#print axioms force
end R3

```
