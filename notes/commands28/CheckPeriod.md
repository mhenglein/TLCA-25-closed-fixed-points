# Row and diagonal periods in a finite table · Lean input

28 December 2026 · [Reproduction](row-replay.md)

Independent algebraic control. For actual closed terms see [OffDiagonal](OffDiagonal.md).

SHA-256 `e9a6690cf0d66f98dca4144457a79393337aca62f6c4a062c8f7a3e7a1ee18d2`

```lean
import Std

/-
Question: does a period of b under the row V(a, -) imply that D^p fixes b,
where D x := V x x?  This tiny finite table tests only that implication.
-/

def V : Bool → Bool → Bool
  | false, false => false
  | false, true  => true
  | true,  false => false
  | true,  true  => false

def D (x : Bool) : Bool := V x x

def DIter : Nat → Bool → Bool
  | 0, x => x
  | n + 1, x => D (DIter n x)

def Fixes (f : Bool → Bool) (x : Bool) : Prop := f x = x

theorem row_fixes_b : V false true = true := by rfl

theorem diag_fixes_a : D false = false := by rfl

theorem diag_sends_b_to_a : D true = false := by rfl

theorem diag_iter_pos : ∀ n, 0 < n → DIter n true = false
  | 0, h => by cases h
  | n + 1, h => by
      cases n with
      | zero => rfl
      | succ n =>
          rw [DIter, diag_iter_pos (n + 1) (Nat.zero_lt_succ n)]
          rfl

theorem diagonal_power_not_two_anchor (p : Nat) (hp : 0 < p) :
    ¬ (Fixes (DIter p) false ∧ Fixes (DIter p) true) := by
  intro h
  have hb : DIter p true = false := diag_iter_pos p hp
  have : false = true := by simpa [Fixes, hb] using h.2
  cases this
```
