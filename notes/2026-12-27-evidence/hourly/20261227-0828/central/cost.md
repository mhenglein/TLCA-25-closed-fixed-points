# All but a constant of the right-depth increase is internal to one active payload

H27-0828. Assume [the cut comparison](activation.md) with its single actual old marker chain for the horizontal endpoint M_(r−1) itself. The previous score/packing proof gives at least t_r−1 right edges to the deepest host in one active component. Use the actual serialized exterior paths

    M₀ → … → M_(r−1).

After them use the prescribed opposite continuation and completion to the protected S root. The following restriction is on those actual vertical paths, not all reductions of the unmarked list.

## One backwards path

Mark the deepest host with a fresh live box at the horizontal cut and follow it to its particular S field. Following the same unlabelled continuations, trace *one syntax position* back through each earlier vertical step. The previous marker need not exist before this cut. Rather, putting a new box at its traced position before any such step will send a live copy to the chosen field. Here are all choices at (λx.M) N:

* A position above or beside the redex stays put. If the chosen position is the contractum root, use the body root unless that root was the replaced variable.
* In the surviving body take the same body constructor, which was below the lambda. It is not the consumed operator. A box there survives the supply.
* Inside an inserted copy, including its root, take the corresponding position in N, forgetting lifting. A live box there goes to every such copy, in particular the chosen one. Extra copies do not interfere. An enclosing step can put tags or prefixes on the result but cannot break a box which it has not crossed as an operator.

These assertions follow directly from the β rule with passive root marks. They compose by induction, including arbitrary later copying. At the end it is always the specified live field which matters. There is no assertion that two different positions have comparable ordinary preimages through an arbitrary β step.

Keep the right edges selected between consecutive hosts by [packing](../../20261227-0728/central/packing.md). During the backwards walk they remain a packing on a path to this one position. Inside the tracked active payload, at a step where this path enters a substituted argument, keep the prefix above the redex and the argument suffix. Let b be the number of selected edges on the body path to the use. Keep the old operand edge just when b>0. This loses max(0,b−1), bounded by max(0,e−1) for the actual use depth e. At a covered application b≤1 by the same overlapping-frame proof. All other internal steps cost zero. One may instead count all edges and charge max(0,e−1) without the frame refinement.

## Why exterior steps do not pay

When an exterior step carries or duplicates the whole tracked raw atom, follow the particular copy. Within the payload all retained edges and the marked site have the old relative positions. A source-frame conflict would persist in that copy, because exterior substitution changes the filling and cannot affect a bound skeleton variable.

At an N substitution into an already active payload the chosen position **cannot** trace into the supplied N, by [part B](activation.md). Otherwise a box freshly installed in that argument would reach the designated field. Thus the path back through this substitution stays in the recipient, preserving all right edges. The same applies if the entire active payload happens to be the substituted variable: then the supposed path is impossible. No new conflict can be introduced on the retained prefix, since a frame is stable under variable substitution. One does not assume that the gross syntax size or gross right depth of the active payload stayed fixed.

Stop at the earliest activation on this occurrence lineage, or at M₀ if the payload was already active there. At a first supply to a dormant template, the recipient was a copy of one present at M₀ and so has right depth ≤n. In the case of entrance into the newly supplied non-variable index, the trace cannot enter its numeral operand by part A. At most three further right edges remain. If the path stays in the dormant template the same bound holds. If the payload is active at M₀ its entire right depth is ≤n. Only one first activation can be encountered.

## Conclusion

On one actual lineage, only inside this one activated raw computation after first activation and only where this traced path enters a supplied argument, the sum of max(0,e−1) for **the particular bound uses** at non-frame contractions must be at least

    t_r−1−n−3 ≥ i+r−d−n−4 ≥ r.

The last estimate just uses i+1≥2^n, n≥4p+11, d≤floor((p−1)/8). The three is once for the whole path. Neither arbitrarily many exterior expansions nor arbitrarily many late pending index substitutions nor merely large arithmetic work elsewhere in the program can meet the test. This is stronger than charging the whole list. It does not bound deep internal supplies on the required path.

The same trace works on a shifted suffix of c blocks from the [previous argument](../../20261227-0728/central/packing.md) with actual count k=t_r−t_(r−c) whenever k−1>n+3. Use M_(c−1) and the remaining prescribed vertical exterior to the same switch. The conclusion is a charge ≥k−n−4 before M_(c−1) on an active lineage. No shared assignment or independent reset is inferred across these different placements.
