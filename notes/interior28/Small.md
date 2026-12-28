# A noncommuting operation · Lean input

28 December 2026 · [Reproduction](replay.md)

Independent abstract control with finite support. No claim about application. See [discussion](retract.md).

SHA-256 `815abe6632403bfd66af653cfb6e5c66738a5d1dd98e7846c004645ab03c3d71`

```lean
import FrontierResearch

namespace FrontierResearch.P28Control

/- Abstract control only: a phase-shift family can have a phase-erasing
   generated value fixed by the same action.  This is not a lambda-calculus
   counterexample; it isolates the missing closure premise. -/
inductive E where
  | phase : Nat → E
  | stable : E
  deriving DecidableEq

def step : E → E
  | .phase i => .phase (i + 1)
  | .stable => .stable

def erase : E → E
  | .phase 0 => .stable
  | .phase (_ + 1) => .phase 0
  | .stable => .stable

def support : E → List Nat
  | .phase i => [i]
  | .stable => []

theorem rawShift (i : Nat) : step (.phase i) = .phase (i + 1) := rfl

theorem stableFixed : step .stable = .stable := rfl

theorem eraseLeavesPhase (i : Nat) : erase (.phase i) = .stable ∨
    erase (.phase i) = .phase 0 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i => exact Or.inr rfl

theorem eraseNotCommute :
    step (erase (.phase 0)) ≠ erase (step (.phase 0)) := by
  intro h
  cases h

theorem generatedFixedOutsidePhases :
    step .stable = .stable ∧ support .stable = [] ∧
      ∃ i, erase (.phase i) = .stable :=
  ⟨rfl, rfl, ⟨0, rfl⟩⟩

end FrontierResearch.P28Control

#print axioms FrontierResearch.P28Control.generatedFixedOutsidePhases
```
