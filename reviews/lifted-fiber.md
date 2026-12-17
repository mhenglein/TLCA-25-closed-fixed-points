# Review of the projection and reverse rates

17 December 2026 · [Proof](../notes/lifted-fiber.md) · [Scope and baseline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7804903070) · [Checks](../experiments/lifted-fiber/trace.py) · [Counts](../results/lifted-fiber/check.json)

**Result.** The separation and failure of exhaustion are ordinary proofs for this specific projection. The unrestricted question is open. Two independent reviews of the finished argument found no material gap. The second requested clarification of the change to a non-strict test. Only the upper construction for (5) persists without the strict cutoff.

## Proof checks

* The first attempt made every periodic class project to P. This alone allows a whole family with a fixedness proof open in a parameter. A different attempted extension, using a prescribed number of open heads before a verified return, would merge the protected point. Substituting H in fⁿ A is the falsifier. Requiring actual cyclic proofs **and** pricing them in (1) keeps A separate.
* Earlier tests using only the first deterministic binder as a free step still left delayed computations inside that binder. An independent check found that three initially unused binders already pay for two pending arguments and one parallel guard correction if the label is consumed next. That estimate does not handle a return with arbitrarily much work after the binder. The final construction gives free forward reduction on the whole certificate arm. A recurring argument from [Growing inputs](../notes/growing-inputs.md) alone would control only zero reverse cost. The outer fields in §4 bound every new comparison even when terms selected from certificates keep changing.
* The projection uses [Ordered links §2](../notes/ordered-links.md#2-actual-joins-including-unfinished-reductions) and the one-sided saving uses [Fixed endpoint §3](../notes/fixed-endpoint.md#3-charging-a-match-between-different-colours). The changed control parameters give eleven front and nine terminal steps. The level-zero slot already contains the literal next anchor. Counting red tokens puts the paid positive-level decoder on the left against this binder. For the alternative family the right old token is the binder. A comparison between two arbitrary decoders would need additional justification.
* The independent check of (5) verified advancing registers in both copies of T even when the enclosing self-application contracts. The cost is the maximum of two bounds. Pending comparisons before the first binder retain the last pair, even at divergent labels. The conclusion uses this family for each fixed choice of p,m,ℓ. No joint separation across different spellings of a rational is needed.

## Reproduction

From the repository root run

    python3.12 experiments/lifted-fiber/trace.py | diff - results/lifted-fiber/check.json
    cd formal
    python3.12 ../experiments/lifted-fiber/trace.py --stdin | lake env lean --stdin

The Python run matched all 30 literal anchor links at G from 1 to 6, including 600 head contractions. It checked seriality and one-round development through 105 register advances, 114 dispatch prefix steps and 160 joins on the second external field with 1 ≤ m ≤ 5, 1 ≤ p ≤ 4 and 1 ≤ n ≤ 8. It tested 15,966 accepted price cycles of length at most five at four cutoffs, including 26,735 tied steps. State 1 uses finite sample dispatchers. The checks do not execute a self-referential interpreter or search the full β quotient.

Lean stdin passed under the repository toolchain. The question was whether the stated price bounds and either kind of step preclude a finite comparison even with ties. After scaling by the denominator, the first example proves this by two natural inductions. It assumes the projected step alternatives, a decreasing rank for tied steps, the weight bound and the uniform register bound. The second checks the direction of the triangle in the existing parallel development library. The initial test used an unavailable induction identifier. The final version uses Nat.strongRecOn. No claim of kernel verification of the λ construction or (5).

**Next test.** In a putative stronger release, follow the first component at the next old input. Can its cost be charged without paying also for steps confined to other components? It would have to retain the distinction from the anchor and handle certificates that spend arbitrarily many rounds reaching a different register.
