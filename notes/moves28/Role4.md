# An expansion at the actual default · Lean input

28 December 2026 · [Reproduction](suppliers-replay.md)

[Argument](suppliers.md). Append this exact fragment to the [base input](../keys28/ClosedKeys.md). The hash is for this fragment. The manifest hashes the complete input. No claim of a general fixed count.

SHA-256 `1f11ad980c7e5063799f248cf4bdee08f41102cd1ef2e3ae4a7f49bb940137e4`

```lean
namespace FrontierResearch.K28.FullKeysProbe4

open T Factor Recurrence FixedTraces Shorten
open Bohm
local infixl:70 " ·ₗ " => T.app

def H (c : Stages.Data) : Closed := Loom.high c
def D (c : Stages.Data) : Closed := FrontierResearch.point (H c)
def eta (z : Closed) : Closed := lam (closedIn z ·ₗ var none)

theorem dToForm (c : Stages.Data) :
    Beta (D c) (Loom.form c (D c)) := by
  apply Beta.trans (FrontierResearch.pointFixed (H c)).symm
  exact Loom.supply c (D c)

theorem etaOfLambda {b : T (Option Empty)} :
    Beta (eta (lam b)) (lam b) := by
  unfold eta
  apply Beta.lam
  rw [closedIn,ren]
  refine .trans .root ?_
  rw [subRen]
  have e : (fun x : Option Empty => plug (var (none : Option Empty))
      (Option.map Empty.elim x)) = var := by
    funext x
    cases x with
    | none => rfl
    | some a => exact nomatch a
  rw [e,subId]
  exact .refl

theorem general {X : Closed} {b : T (Option Empty)}
    (w : Beta X (lam b)) : Beta (eta X) X := by
  have t : Beta (eta X) (eta (lam b)) :=
    .lam (.app (weaken w Empty.elim) .refl)
  exact t.trans (etaOfLambda.trans w.symm)

theorem etaD (c : Stages.Data) : Beta (eta (D c)) (D c) :=
  general (dToForm c)

#print axioms etaD
end FrontierResearch.K28.FullKeysProbe4
```
