# Two-element control · Lean input

28 December 2026 · [Reproduction](row-replay.md)

See [the limitations](../../reviews/commands28/own.md). This does not satisfy the fixed point principles of pure lambda calculus.

SHA-256 `2ad711e792b725c5be3dca3dbbb86d376150c97f8697ee473c2e747779516001`

```lean
/- A finite algebraic control for the own-row implication.

   This is deliberately not a lambda-calculus model. It checks which
   conclusions use only the displayed diagonal and row equations. -/
namespace OwnForceToy

inductive X where
  | a
  | b
deriving DecidableEq, Repr

open X

def V : X → X → X
  | a, a => a
  | a, b => b
  | b, _ => a

def D (x : X) : X := V x x

/- The simplest interpolated operation with `U a x = x` has a different
   diagonal from `D`. This models the exact missing readback premise. -/
def U (_ : X) (x : X) : X := x

theorem diagonal_unique : ∀ x, D x = x → x = a := by
  intro x h
  cases x with
  | a => rfl
  | b => simp [D, V] at h

theorem row_has_extra : V a b = b := by rfl

theorem diagonal_at_a : D a = a := by rfl

theorem diagonal_at_b : D b = a := by rfl

theorem row_a_is_identity : ∀ x, V a x = x := by
  intro x
  cases x <;> rfl

theorem interpolated_values : U a a = a ∧ U a b = b := by
  exact ⟨rfl, rfl⟩

theorem interpolated_diagonal_differs : U b b ≠ D b := by
  simp [U, D, V]

end OwnForceToy
```
