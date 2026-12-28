# Payloads control · Lean input

28 December 2026 · [Reproduction](surface-replay.md)

A separate review control. See [discussion](../../reviews/commands28/surface.md).

SHA-256 `8ce352b2144c0b607228800144af940091c0df5d2df5c0f1d51bde4a6d0bfe17`

```lean
import FrontierResearch

/-! The decoder/checker interface used by the ordinary compiler.  `Payload` is
    independent of F; only the total Boolean checker receives F.  This mirrors
    the intended implementation, where a natural decodes to syntax plus two
    finite path codes and the checker verifies the paths against F. -/

namespace TapecompilePayloadCheck
open FrontierResearch
open FrontierResearch.T

structure Payload where
  y : Closed
  z : Closed
  leftCode : Nat
  rightCode : Nat

def rank (A : Nat → Prop) [DecidablePred A] : Nat → Nat
  | 0 => 0
  | i + 1 => rank A i + if A i then 1 else 0

def selected (decode : Nat → Option Payload)
    (check : Closed → Payload → Bool) (F : Closed) (j : Nat) : Closed :=
  match decode j with
  | some p => if check F p then p.y else point F
  | none => point F

def select (A : Nat → Prop) [DecidablePred A]
    (decode : Nat → Option Payload)
    (check : Closed → Payload → Bool)
    (F : Closed) (i : Nat) : Closed :=
  selected decode check F (rank A i)

theorem selected_fixed
    (decode : Nat → Option Payload)
    (check : Closed → Payload → Bool)
    (sound : ∀ F p, check F p = true → Fixed F p.y)
    (F : Closed) (j : Nat) : Fixed F (selected decode check F j) := by
  unfold selected
  cases h : decode j with
  | none => simpa [h] using pointFixed F
  | some p =>
      by_cases hp : check F p = true
      · simpa [selected, h, hp] using sound F p hp
      · simpa [selected, h, hp] using pointFixed F

theorem select_valid
    (A : Nat → Prop) [DecidablePred A]
    (decode : Nat → Option Payload)
    (check : Closed → Payload → Bool)
    (sound : ∀ F p, check F p = true → Fixed F p.y)
    (F : Closed) (i : Nat) (_hA : A i) : Fixed F (select A decode check F i) := by
  exact selected_fixed decode check sound F (rank A i)

theorem select_covers
    (A : Nat → Prop) [DecidablePred A]
    (decode : Nat → Option Payload)
    (check : Closed → Payload → Bool)
    (complete : ∀ F x, Fixed F x →
      ∃ j p, decode j = some p ∧ check F p = true ∧ p.y = x)
    (rank_surjective : ∀ j, ∃ i, A i ∧ rank A i = j)
    (F x : Closed) (hF : Fixed F x) :
    ∃ i, A i ∧ select A decode check F i = x := by
  obtain ⟨j, p, hd, hc, hy⟩ := complete F x hF
  obtain ⟨i, hA, hi⟩ := rank_surjective j
  refine ⟨i, hA, ?_⟩
  simp [select, selected, hi, hd, hc, hy]

end TapecompilePayloadCheck

#print axioms TapecompilePayloadCheck.select_covers
```
