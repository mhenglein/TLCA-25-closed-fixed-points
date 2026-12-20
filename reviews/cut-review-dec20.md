# Independent review of the projected cut

20 December 2026 · [Scope on #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7882300162) · [§§15.1–15.2 of the pinned draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/6b5421b50df47a3bf4f1b26015020e13a25086e1/notes/universal-dec20.md#151-the-machine-and-a-cut).

**Verdict.** I found no counterexample to the cut lemma, including when the next lookup disappears. The argument below supports the stronger assertion that all relevant intervals occur on the single head sequence. This is an ordinary review and bounded independent check. It does not certify the rest of the classifier or resolve the [closed fixed-count problem](../research/problem.md).

## Which visit is selected

Use the draft's unshared machine, indexing visits from 1. A cut after t original visits selects the first surviving visit with original index greater than t. Take parent links from this visit back to the root. For each right edge record the original time of the saving push and the original time of the lookup that actually entered its argument on this path. The operand visit itself can lie past the cut. Both endpoints of the interval lie on or before the cut. A single environment entry can be read several times, so the saving push by itself cannot determine the second endpoint.

In a single contraction the visits to the redex and its binder disappear, as do lookups through the associated binding. This follows by following an actual push, then its pop, then each lookup. The new run enters the selected copy with the saved environment on its free names. Freshening all binders first makes this substitution capture-free. There is no infinite run of just these deletions. The body root survives unless it is the bound variable, in which case the operand root survives. The operand root cannot itself be a lookup bound by this same redex. An empty-stack display survives.

Here is a case check of the change at the cut.

* If the selected visit survives, its lexical path can pass through at most one occurrence of the contracted syntax position. When it uses the contracted argument, the edge from the saving push to that lookup disappears. Any new right edges in its place are through the body, reached after that push and before that particular lookup. Those endpoints are strictly internal. Every other right edge keeps its push and lookup.
* If the selected visit was the redex or the immediately following pop, the selected site becomes the root of the substituted body. Even for the identity body the old path does not yet include the operand edge. The new root inherits the incoming path, without adding an interval.
* If it was a lookup through the contracted binding, the inserted root now occupies the selected variable site. The old lexical path to that site runs through the body. It has not yet jumped to the saved operand. Deleting the earlier redex and binder removes left and body edges on this path. It cannot create an interval for the skipped jump.

Thus a step may refine an interval, including to no pieces. It cannot insert a crossing. This remains true when the cut is inside a sequence of deletions from several steps, by applying the argument to one step at a time using inherited times.

## Why distinct paths can be compared

Until the head redex is contracted, every step is inside its body, its operand or a later argument. Contracting it first and replaying such a step in every surviving copy gives the same residual syntax up to α. It also leaves the same time labels. The head pop binds exactly those lookups removed by the head step. An internal step has its own disjoint push, pop and lookup visits. A copied internal step acts on the visits to each actual copy. An erased argument has no visits. This explanation concerns dynamic visits, even when two reduct subtrees have identical syntax.

If there is a lookup before or at the cut, the initial head redex has already been pushed and popped. If the path has yet to contract it, append that step. Only an interval beginning at its push could be lost. No internal step could have introduced such an interval since its own push is later and any new interval lies strictly inside the old one. Thus any lost interval was already present initially. Commute the head step to the front as above. The prefix through the cut is now strictly shorter. If there is no lookup, there is no right edge through the cut on any later reduct. Induction gives the single head sequence assertion. Along that sequence the refinements are nested, proving noncrossing.

Keeping the *same original cut* is essential. This argument does not compare arbitrarily chosen visits on different reducts.

## Independent check

Run `python3.12 -B experiments/cut-review-dec20/check.py` at the repository root. The [checker](../experiments/cut-review-dec20/check.py) imports none of the producer's code. It uses named syntax with fresh binders after every contraction, a visit table, links back to the allocating push and actual lookup, and direct traversal of parents. It checks containment in the entire family on the head sequence at each cut, as well as noncrossing on that sequence.

For the 256 structured examples and 600 generated examples (seed 25012026), the run checked 71,989 paths of length at most four, counting the empty path, and 4,736,236 path/cut pairs. Of those pairs, 540,069 had a deleted next lookup and at least one interval on the projected path. There were 77,332 such deleted pops and 77,960 such deleted pushes.

The visit limit was 75 for 851 terms and 37 for five whose head reduction exceeded 800 nodes at the larger limit. No successor was skipped at the 1,100-node exploration threshold. For 407 inputs the original trace ended at its limit without a display. The checks only cover their recorded cuts.

**Failed control and repair.** The first implementation stopped at the last retained event in a bounded trace. It appeared to lose interval [10,73] on example 135 at cut 74. When the last events disappear on the head path, the next selected visit can be past the original budget. The corrected checker executes one further visit on the reduct. Its exact timestamp is immaterial since all interval endpoints precede it. The regression check now recovers [10,73]. Truncation alone gives no negative conclusion about termination.
