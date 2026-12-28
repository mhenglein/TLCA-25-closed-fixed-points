# The original ordinary delay control · Lean input

28 December 2026 · [Reproduction](price-replay.md)

See [the argument](price.md) and [the scope of the independent tests](../../reviews/commands28/price.md).

SHA-256 `45f5923bcfee3a858feeca5b7427a7063e00b3f5c193965920e2efa15eed061f`

```lean
import FrontierResearch.JoinCost.Delay

namespace FastDelivery
open FrontierResearch
open FrontierResearch.T
open FrontierResearch.Directed.Budget
open FrontierResearch.Directed.Delay

local infixl:70 " ·ₗ " => T.app

/- The existing C025-style delayed witness really pays its h dummy
   applications before any lambda endpoint is reachable. This is the
   charged side of the mixed-cost proposal; the later two-binder delivery
   is a separate, zero-cost projection. -/
example {F : Closed} {h i : Nat} {u : T (Option Empty)}
    (d : Rounds i (point h F) (lam u)) :
    ∃ j, i = j + h ∧
      Rounds j (half h ·ₗ seed h ·ₗ code F) (lam u) := by
  exact spent d

end FastDelivery

#print axioms FrontierResearch.Directed.Delay.spent
```
