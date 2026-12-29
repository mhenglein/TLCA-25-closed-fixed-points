# Certs control · Lean input

28 December 2026 · [Reproduction](surface-replay.md)

A separate review control. See [discussion](../../reviews/commands28/surface.md).

SHA-256 `d8c0affa350910a59723fcee64d41bd1b8ced91f20cb7bc3974efc3d3d272108`

```lean
import FrontierResearch

/-! A small independent check of the certificate-table core used in the
    ordinary compiler audit.  The decoder is intentionally abstract here:
    the separate report explains how finite syntax/path codes make it a total
    computable decoder.  This file checks the logical part of the construction
    against the project's actual `Fixed`, `Red`, `point`, and `churchRosser`
    definitions. -/

namespace TapecompileCheck
open FrontierResearch
open FrontierResearch.T

structure Certificate (F : Closed) where
  y : Closed
  z : Closed
  left : Red (T.app F y) z
  right : Red y z

def selected (decode : ∀ F : Closed, Nat → Option (Certificate F))
    (F : Closed) (j : Nat) : Closed :=
  match decode F j with
  | some c => c.y
  | none => point F

theorem selected_fixed
    (decode : ∀ F : Closed, Nat → Option (Certificate F))
    (F : Closed) (j : Nat) : Fixed F (selected decode F j) := by
  unfold selected
  cases h : decode F j with
  | none => simpa [h] using pointFixed F
  | some c => exact c.left.sound.trans c.right.sound.symm

def rank (A : Nat → Prop) [DecidablePred A] : Nat → Nat
  | 0 => 0
  | i + 1 => rank A i + if A i then 1 else 0

def select (A : Nat → Prop) [DecidablePred A]
    (decode : ∀ F : Closed, Nat → Option (Certificate F))
    (F : Closed) (i : Nat) : Closed :=
  selected decode F (rank A i)

theorem select_valid
    (A : Nat → Prop) [DecidablePred A]
    (decode : ∀ F : Closed, Nat → Option (Certificate F))
    (F : Closed) (i : Nat) (_hA : A i) : Fixed F (select A decode F i) := by
  exact selected_fixed decode F (rank A i)

theorem select_covers
    (A : Nat → Prop) [DecidablePred A]
    (decode : ∀ F : Closed, Nat → Option (Certificate F))
    (complete : ∀ F x, Fixed F x →
      ∃ j c, decode F j = some c ∧ c.y = x)
    (rank_surjective : ∀ j, ∃ i, A i ∧ rank A i = j)
    (F x : Closed) (hF : Fixed F x) :
    ∃ i, A i ∧ select A decode F i = x := by
  obtain ⟨j, c, hd, hy⟩ := complete F x hF
  obtain ⟨i, hA, hi⟩ := rank_surjective j
  refine ⟨i, hA, ?_⟩
  simp [select, selected, hi, hd, hy]

theorem certificate_exists_for_fixed
    (F x : Closed) (hF : Fixed F x) :
    ∃ z, Red (T.app F x) z ∧ Red x z :=
  (churchRosser.mp hF)

end TapecompileCheck

#print axioms TapecompileCheck.select_covers
```
