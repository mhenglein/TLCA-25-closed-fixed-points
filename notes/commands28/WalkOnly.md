# WalkOnly control · Lean input

28 December 2026 · [Reproduction](late-replay.md)

A separate review control. See [discussion](../../reviews/commands28/late.md).

SHA-256 `672861a20cd51ebef7e8672ec2a69b4afdf137dba64e8d5b362bfe5c65d254af`

```lean
import FrontierResearch.JoinCost.Average
import FrontierResearch.Directed.Separate

set_option autoImplicit false

#check FrontierResearch.JoinCost.Average.obstruction
#check FrontierResearch.JoinCost.Average.localBound
#check FrontierResearch.JoinCost.Average.common
#check FrontierResearch.Directed.Separate.infinite

namespace LateObstructionCheck
open FrontierResearch
open FrontierResearch.T
open FrontierResearch.Stages
open FrontierResearch.Directed
open FrontierResearch.Directed.Budget
open FrontierResearch.Directed.Project
open FrontierResearch.JoinCost.Average

/- The existing average obstruction has the desired quantifier shape for one
   fixed class, but its predicate is Walk, not Trap28's `easy`. -/
example (c : Data) (h : ¬ Infinite (classifier c)) :
    ∃ X, Fixed (classifier c) X ∧
      ∀ b, ∃ Z n, End c Z ∧ Beta X Z ∧ ¬ Walk c b n 0 Z := by
  exact obstruction h

/- The one-tag MissingTag conclusion is a single endpoint and all of its
   zero-round descendants, so this check deliberately does not claim that
   those descendants are distinct or have unbounded prices. -/
end LateObstructionCheck
#print axioms FrontierResearch.JoinCost.Average.obstruction
```
