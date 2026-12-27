# meanings.lean

Historical Lean input for coordinator/pair-review. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.UniformViews.Expose
-- Do the imported relations have the intended full-beta, variable-head
-- and right-slot meaning? Verify that the spine used here is really r r.
open FrontierResearch FrontierResearch.UniformViews
#print FrontierResearch.T
#print FrontierResearch.Closed
#print FrontierResearch.Beta
#print FrontierResearch.Red
#print FrontierResearch.Par
#print FrontierResearch.Rigid
#print FrontierResearch.BohmView.Head
#print FrontierResearch.spine
example {A : Type} (x : A) : spine x 1 = T.app (T.var x) (T.var x) := rfl
#check @WeakHead.factor
#check @Expose.pull

```
