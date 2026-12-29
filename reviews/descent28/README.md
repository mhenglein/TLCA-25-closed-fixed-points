# Review of the fixedness admission tests

28 December 2026 · [S28 results](../../notes/descent28/README.md) · [Lean sources and reproduction](../../notes/descent28/README.md#reproduction)

Two independent passes challenged the earlier wait calculus. The second pass then tried to force a duplicate assignment and checked the two new contracts. This record includes the original objections, qualifications, changes and additional tests.

* [Comparison of waiting terms](waits.md) corrects a confusion between a failed search and an unfinished reduction. The unranked action loop does not refute induction on an actual join.
* [Search for another class](extra.md) gives a family of fixed terms for the old operator. The classes have not been separated.
* [Proof priority and diagonal](duplicate.md) gives a certified duplicate, the forced consequence of assigning opposite classes to it, and the missing halting premise in a proposed impossibility proof.

## A disagreement about nonliteral spellings

The independent contract review accepted the joint kernel in both directions, row injectivity, the exact counts under the two alternatives, and infinitude outside the commands, conditional on Menu. It objected to taking a total syntax coloring in Tape. For example W = (λz.A) Ω is an application and W = A. Hence Q A W = W. There is no positive constructor in Paint for the nonliteral r(A,W). If the program must print that particular expression on the A side then the contract fails. Printing it on the B side forces merger. This is a genuine objection to using Tape for **arbitrary** choices between the two answers.

In the stated [omission policy](../../notes/descent28/two.md#5-a-smaller-witness-for-a-mistaken-assignment), finding W = A allows suppression. The permanent link at r(A,A) then witnesses the required Listed assertion by **conversion**. The print at the suppressed record is a filler. Missing a comparison could still cause merger. In particular nothing here ensures that every proof of W's fixedness is handled correctly by any given budget.

A direct check in [Schedule](../../notes/descent28/Schedule.md) constructs both Menu and Tape for that policy. It begins with the literal three levels, then a sequence of jobs. Each later job is a filler, a certified left call or a certified right call, and the partner prints b. The hypotheses require actual dispatch, distinct addresses and coverage of the two kinds of proof records. For left requests, the coverage hypothesis explicitly permits a conversion to A instead of a later job. No hypothesis identifies the value assigned to a job's argument.

The proof colors the literal tag a and the two **programs at level zero** true, everything else false. Program uniqueness uses only the last address. It makes no decision on the β-class of an argument. Hit is a predicate on actual left payloads printed at some later index. Multiple proofs and arbitrary repetitions are allowed. The proof derives the implication from Hit to equality with B and the exact conflict criterion. Thus the counterexample W does not refute this application of Tape. The color is a mathematical witness used in a proof, with no role in the runtime compiler.

## A second objection about raw names

In [Pull](../../notes/descent28/Pull.md), the review asked if two proofs about one spelling with different outcomes would require contradictory assignments to the same raw syntax. Raw labels of d(x) are functional by the choice of numbering. Extra requests use r(z). There is **no** uniqueness assumption on the targets of the extra relation at z, no requirement to assign the target to the exposed r(z) syntax, and no implication from assignment equality to equality of proof records. Each original program has an address and an assigned response. If two programs print equal requests for different responses then the two represented values coincide, precisely a situation the proof permits. This does not invalidate the conditional argument.

The ordinary construction must still justify all contracts. In particular, coverage by proofs refers to the same recursively installed expressions as the print programs. Recognizing the labels of raw terms is only a c.e. graph used with finite witnesses. The description includes failed trials, which are required to terminate. The bound on a failed **comparison with A** is part of an example policy. There is no claim of a bound on the time until a genuine conversion is found. The [T3 comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8145061249) does not supply one for this syntax.

## Checks and confidence

The conditional implications were checked using the repository definitions. All five final developments plus the scheduled extension have axiom reports and replay tests. An early comment in FullTest called the repair test merely sufficient. Under Tape alone this implication holds. When every designated bad expression equals B, the condition is also necessary for separation, vacuously. [Compass](../../notes/descent28/Compass.md) corrects the comment. The finite controls explicitly distinguish a given congruence from its concrete λ realization.

**Open.** No proof that the indexed omission policy, or any other computable policy, protects the two answers. No result here rules out every coordinated policy or solves the count problem for arbitrary operators.
