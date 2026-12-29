# Do the restrictions on two commands cost anything?

28 December 2026 · J28 · [question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8145136721) · [problem](../../research/problem.md)

## Target and test

The [S28 calculation](../descent28/two.md) gives, conditionally, the [C027 rows](../../research/claims/C027.md) with a severe restriction on collisions across commands. Could this restriction itself be impossible? This matters to choosing the search target. If imposing it costs nothing, a general contradiction would also obstruct the original C027 criterion. If the restriction adds strength, a negative result for this list need not settle the earlier criterion.

Attack from two sides. First, attempt a wrong answer forced by a diagonal that has its own independent proof of fixedness. Test whether any proposed rule mistakes totality on all finite inputs for a promise conditional on fixedness. Second, try to produce the stronger rows **from the original criterion**, copying the underlying operator in a projection and using a single C021 list to enforce injectivity. Test first with a constant row, then the identity and two rows with a common fixed value. Check the kernel in both directions. Check whether a fixed point of the original row lifts without assuming the second component equation for the lift.

## Route

Adapt [C010](../../research/claims/C010.md) using one common marker, allowing an enumerable restriction on the commands. Represent selected commands and fixed values by the same pairing. Use actual fixedness in the printer's predicate, but build its list independently of the output terms using a raw operator parameter. Create the operator by ordinary self-application. Try to show that off-command rows necessarily have infinitely many solutions by a strictly smaller join at the untouched input. A complete proof for the two commands requires both inclusions for each fixed set, the exact cross-command equality, all remaining rows and the distinction between an implication and an unconditional example. Test the competition between the older joint fixed-point theorem [A105](../joint-images.md) and a single operator.

An additional challenge is whether an arbitrary finite example supplies the required two original commands. Do not infer this from a theorem that preserves known rows. Stop a subproblem on resolution, circularity or five inconclusive routes. No claim of an unconditional spectrum from a conditional realization.
