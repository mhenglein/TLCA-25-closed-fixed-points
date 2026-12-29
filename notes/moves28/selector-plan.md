# Selecting a value at the unknown fixed point

29 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8168549265) · [Local result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8168883343) · [Proof](selector.md) · [Controls](selector-limits.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `1d95f28113e1e4ecc72f6623b73fbd9445a69743`, draft #196. New paths only under the four moves28 directories. Preserve the problem, ledgers, library and publication freeze.

[Fresh links](fresh.md) and [printing the supplier](inner.md) allow an unprinted family. Change how the parameter is chosen. If X solves the new equation, require the parameter to be the operator's own chosen fixed point at X. This resembles [choosing at a row](../resolution/own-row.md) but uses the unknown X as input. The first possible failure is a second family at that very choice.

1. For an arbitrary closed selector h and z = h(P(z)), identify all solutions via fixed points at P(z). Check both directions. Test whether a collision between selected values forces their input rows to agree.
2. With the ordinary Curry selector, try a recursive term retaining a last argument until the selector acts. Account for reductions under binders, mixed stages and both printed endpoints when comparing it with z or a second label. Success requires a closed injection with explicit fixedness and separation.
3. Independently look for a class fixed at P(z) that is never selected. Compare a function on β-classes with a closed selector. A finite answer for TLCA 25 needs a closed term and coverage.
4. Stop on a proof, a counterexample or five to eight unresolved versions. If Curry admits an injection, isolate which step uses the chooser's syntax and reassess [the unrestricted selector test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8168891656).

The concrete Curry operator is settled. Whether a specified P-fixed class is omitted remains open. See [review](../../reviews/moves28/selector.md) and [replay](selector-replay.md).
