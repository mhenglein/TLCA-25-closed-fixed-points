# Review of the diagonal and the visit recurrence

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7725295938) · [Ordinary argument](../notes/diagonal-choices.md) · local base `0f8dd5c8e672e24c6ee2ca6f4c85339f077563e4`

## Independent readings

* The first reading checked §§1–3. The rigid probe has exactly one possible surviving site and its loss would give a constant diagonal. Accounting for the last unsupplied binder is necessary twice, in converting a k-ary choice back to a unary one and when connecting the examples at the literal F. An arbitrary pointwise choice suffices by [A108](../notes/closed-choices.md#2-why-the-tests-can-be-repeated). Computing the operand costs by searching inlined syntax for the two permanent pushes uses fixedness. The unit bound at a literal productive specialization needs only the open unary head paths.
* The second reading checked jumps and descents in §§4–5, the rational test and both defective matrices. The inserted application and binder visits precede any lookup inserted at the same root. Neither deleted visit can be the display or the permanent push defining a descent. At the first failed test the B columns coincide and the A column totals are 4 and 1. The successful example has an explicit factorization.

### Arithmetic

In the boundedness test a zero tail is allowed. Finite order is tested on the cyclic span of the initial window. For the experiment, use the successive independent powers of the window as basis and stop at their first dependence. The resulting shift sends the last basis vector to the coefficients of that relation, with the sign reversed. A return of the first basis vector modulo the prime gives a return of the whole matrix, since powers of this vector give every basis vector even modulo the prime. Thus the **first** modular return suffices for an exact check. If the true order were finite, reduction would be injective on the cyclic group by the binomial argument. Without restricting to this span a nonperiodic unused direction could give a wrong answer.

## Experiment

Use `python3.12 -B experiments/diagonal-choices/trace.py` and the [checked values](../results/diagonal-choices/trace.json) with Python 3.12.4. No randomness. A third reading independently checked the implementation and counts.

* For all one-step contractions with closed sources through ten nodes, compare the inverse words with the original machine trace. Each step uses the [two substitution implementations](../experiments/regular-separation/probe.py). There were 7,705 contractions and 11,109 original visits. One reduced trace reached the limit of 140 dispatched nodes. Its comparison uses that prefix only, and termination there is UNKNOWN.
* The four literal growing programs gave 38 measurements with 456,782 visits in the selected segments. The full predicted sequence of positions agreed at each one. The test included 25 fields in an ordinary choice and twelve open equations. The samples take the two bottom frames after 300 visits and use a 200,000 visit cap after choosing a field. Permanent status uses the proof. An insufficient prefix or an unfinished field would be UNKNOWN.
* All four direct tests returned unbounded with a recurrence of order three before restriction. The two deficient matrices gave the inconclusive and bounded outcomes respectively. The script checks twelve pairs of visit equations there. All samples have p = 1. Row elimination uses rational arithmetic. Primes in the implementation are limited to 3, 5, 7, 11 and 13, with at most 5,000 powers. Exhausting either list gives UNKNOWN.

The bounded measurements do not decide the growth of an arbitrary stream. The decision on the specified promise uses the ordinary proof. No formal verification.
