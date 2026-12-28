# A toggle on known answers · Lean input

28 December 2026 · [Reproduction](dual-replay.md)

See [the argument](dual.md) and [the scope of the independent tests](../../reviews/commands28/dual.md).

SHA-256 `e5c8fca4700c1354abdadd5af1ff277be2ee36cd43117dca6377220a06966023`

```lean
/- A finite row can have an internal fixed-point-free toggle.  This is an
   abstract control only; it does not totalize the toggle on all lambda terms. -/

namespace TLCA25DiagDepth

def V : Bool → Bool → Bool
  | false, false => false
  | false, true  => true
  | true, _      => false

def toggle : Bool → Bool
  | false => true
  | true  => false

theorem row_fixed (y : Bool) : V false y = y := by
  cases y <;> rfl

theorem toggle_fpf (y : Bool) : toggle y ≠ y := by
  cases y <;> decide

theorem toggle_stays_row_fixed (y : Bool) : V false (toggle y) = toggle y := by
  exact row_fixed _

theorem diagonal_unique {x : Bool} (h : V x x = x) : x = false := by
  cases x <;> simp [V] at h ⊢

end TLCA25DiagDepth

#print axioms TLCA25DiagDepth.row_fixed
#print axioms TLCA25DiagDepth.toggle_fpf
#print axioms TLCA25DiagDepth.diagonal_unique
```
