# A permissive relation can discard a variable · Lean input

28 December 2026 · [Reproduction](probes-replay.md)

[Independent checks and subsequent repairs](../../reviews/keys28/probes.md). This control is separate from the final proof.

SHA-256 `67f987fd78b9f3e68781d5e896fc2c969105d6250e3e4af9be828d58dd00b28e`

```lean
import FrontierResearch.FixedTraces.Pairing

/- The existing structural pairing relation has an explicit `bad` branch:
   once an overapplied distinguished variable occurs, the opposite side is
   unconstrained.  This is a direct audit of that branch, independent of the
   generic Shape relation in ShapeGap2.src. -/
namespace FrontierResearch.K28SameBad
open FrontierResearch
open T
open FrontierResearch.FixedTraces.Record
open FrontierResearch.FixedTraces.Pairing

local infixl:70 " ·ₗ " => T.app

def left : T Bool := var false ·ₗ var false ·ₗ var false
def right : T Bool := var true

theorem same_bad :
    Same (var none : T (Option Empty)) (var none : T (Option Empty))
      0 false left right := by
  exact .bad (.inl (show Over false left from .two))

theorem left_rigid : Rigid left := by
  intro _ p
  cases p with
  | app a b =>
    cases a with
    | app a b => cases a; cases b; cases b; rfl

theorem right_not_left_reduct : ¬ Red left right := by
  intro h
  have e : right = left := (left_rigid.eq h)
  cases e

end FrontierResearch.K28SameBad
```
