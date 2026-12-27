# rotation_obstruction · Lean input

Two positions with ordinary product equality. The last two lines ask for the axiom inventory. Passed with warnings treated as errors.

[Transcript](../../../results/wave27/periods/rotation_obstruction.txt) · [Replay](../README.md#replay) · SHA-256 `28b1b906de31b7d65b12cd16eb3889fd95e18be7de0ba70eba5f2bf9c16039c4`

```lean
/- A two-coordinate rotation sees fixed points of f^2, not of f. -/

def rot2 {α : Type} (f : α → α) (p : α × α) : α × α :=
  (f p.2, f p.1)

theorem rot2_fixed_iff {α : Type} (f : α → α) (p : α × α) :
    rot2 f p = p ↔ f (f p.1) = p.1 ∧ p.2 = f p.1 := by
  constructor
  · intro h
    have h₁ : f p.2 = p.1 := congrArg Prod.fst h
    have h₂ : f p.1 = p.2 := congrArg Prod.snd h
    exact ⟨(congrArg f h₂).trans h₁, h₂.symm⟩
  · rintro ⟨h₂, h₁⟩
    apply Prod.ext
    · exact (congrArg f h₁).trans h₂
    · exact h₁.symm

theorem rot2_diagonal_fixed_iff {α : Type} (f : α → α) (x : α) :
    rot2 f (x, x) = (x, x) ↔ f x = x := by
  constructor
  · intro h
    exact congrArg Prod.fst h
  · intro h
    exact Prod.ext (h) (h)

/- The theorem is intentionally only an orbit statement. It does not claim
   that a fixed point of f^2 is fixed by f. -/

#print axioms rot2_fixed_iff
#print axioms rot2_diagonal_fixed_iff
```
