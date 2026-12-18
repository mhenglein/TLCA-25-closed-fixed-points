# Review of shortening paths between fixed points

18 December 2026 · [Argument](../notes/selector-comparisons.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7855147667) · Based on `8f81a93bb48a7f3f92b794c21f3963c0fcd589e9`

**Status.** The path proofs, algebraic selector argument, kernel example, history implementation and counterexamples are ordinary mathematics. The certificate below checks the boundary induction under explicit assumptions. The unrestricted count is open.

## Adversarial checks

* Two independent readings checked the shared pin argument and the movement of the first and last slots. Coincidence requires identical wait indices. A shared position changes from the left source to the right target. A copy that survives only on one side still uses its own original generator. The search can ask for the final path only. Permanent waiting is needed to derive the path, never to validate a reply.
* An initial pairing calculation had too little endpoint padding. The final proof uses (5), with k pins at **each** end. At N=3k+1 it leaves k pins in the middle. N=3k permits the single jump from the last first-block pin to the first last-block pin. This falsifies that blocking calculation at the smaller arity.
* The stronger unrestricted swap of two k-step paths failed. The last target of the first path and first source of the second path are constants. A proposed replacement by pin texts works only after the search, too late to justify the next swap. An independent check found the Ω word counterexample in §7. In the accepted proof all swaps across lists have a first target and second source among different waits. The one-list moves use (4), including its extra composite generator.
* An independent review checked the minimal pair choice, the two competing searches and the complete histories. The choice of pairs with no reverse is made in advance, and the relation is c.e. once the finite constants are fixed. The fallback need only preserve the two endpoints. The exclusion of fixed points applies to internal levels.
* Separate checks of the synchronization induction and terminal induction in §6 confirmed the order of composition and both power shifts. Use polynomial solutions at the two trial parameters **before** solving their joint recursion. The last step uses two specializations of a common term. The outside families can act identically on every input even if their codes differ. [Peng §§2.2–2.4](https://hexagonmath.org/pdf/2612.01329v1#page=3) supplies the original identity case. The action at a common parameter in the general joining step is A, then A². A separate check of the list example uses the [literal list kernel](../research/claims/C021.md) and disjoint tags. At the only overlapping V patterns all three arguments coincide, so they link the same U. No result about all realizers of a kernel follows.
* The two tests Ω and Ω Ω in §7 serve different purposes. The latter excludes a literal Ω head and excludes replacing the last Ω field by the input variable. The retraction has no normal fixed point because the Ω field remains under a rigid head. A second reading checked the argument with that field and the pending-operator tests for the tag family. The example supplies infinitely many ordinary selector results and infinitely many omissions. It leaves the possibility of a single selector result at other operators undecided.

## Replay

The question for Lean was whether the suffix, interior and prefix sets suffice for all k in (5), assuming the two-move rule, monotonicity and splitting. Run from the checkout with the pinned toolchain.

```sh
python3.12 -B experiments/selector-comparisons/replay.py
export LEAN_NUM_THREADS=1
cd formal
python3.12 -B ../experiments/selector-comparisons/replay.py --stdin | lake env lean --stdin
```

* Python 3.12.4 passed. Both the de Bruijn and named substitution checkers of [Fixed descent](../experiments/fixed-descent/control.py) replayed applications at two effective codes, five tag cycles and the stutters used in the word control. Finite checks covered 609 words through weight 12, target distance 4, 266 ladder sizes and 24,048 swaps over 363 lists of row sizes. The word computation assumes the three transition cases proved in §7. These checks do not decide general β inequality or any fixed count.
* Lean 4.33.1 passed on stdin. `Ladder.boundaries` depends on `propext`, `Classical.choice` and `Quot.sound`. The hypotheses in `Rules` include the two-move inclusion. Lean checks its use for arbitrary edge sets inside the stated boundary argument. The derivation of the inclusion by marking, search programs, multi-list application and the mathematical consequences are outside this test. No new Lean module or axiom is used.

**Next test.** Find a map fixing both ends of a shortest path that carries a single internal point back into an exhaustive fixed set. The preservation calculation alone gives no such map.
