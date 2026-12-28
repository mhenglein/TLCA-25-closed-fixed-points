# Abstract separation without self-application · Lean input

28 December 2026 · [Reproduction](dual-replay.md)

See [the argument](dual.md) and [the scope of the independent tests](../../reviews/commands28/dual.md).

SHA-256 `b0fd97900eee65c00bc4a3dac0917e08056756cdb70f3c88ad7f4e5f53a7c10b`

```lean
/- A direct abstract countermodel to the algebraic implication.
   It is not a lambda-calculus implementation. -/

namespace TLCA25DiagCollapse

def V : Bool → Bool → Bool
  | false, false => false
  | false, true  => true
  | true, _      => false

def D (x : Bool) : Bool := V x x

theorem diagonal_unique {x : Bool} (h : D x = x) : x = false := by
  cases x <;> simp [D, V] at h ⊢

theorem rowA_fixes_A : V false false = false := by rfl

theorem rowA_fixes_B : V false true = true := by rfl

theorem distinct : (false : Bool) ≠ true := by decide

def sel : Bool → Bool
  | false => true
  | true  => false

theorem sel_law : ∀ x, V x (sel x) = sel x := by
  intro x
  cases x <;> rfl

theorem sel_hits_B : sel false = true := by rfl

end TLCA25DiagCollapse

#print axioms TLCA25DiagCollapse.diagonal_unique
#print axioms TLCA25DiagCollapse.rowA_fixes_B
#print axioms TLCA25DiagCollapse.sel_law
```
