# Audit of the critical supply test

17 December 2026 · [Argument](../notes/critical-supplies.md) · [Question and scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7814486848) · branch `codex/tlca25-captured-arguments-20261217` from main b93cc680, extending [532ac7a0](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/532ac7a047ad1b5acc970370793190cbb3f91c34).

## Counterchecks

* **The five-step shift.** Earlier or later incoming suppliers need not be identical under two projections, even at unbounded rank. See the [actual example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8743c016b6c7dbbb9f01adf308d9d18506f9424b/notes/returning-supplies.md#6-why-not-align-an-incoming-supplier-directly). We compare a fixed exterior **start** by forward delivery, or charge a deleted prefix using the last loss of that path. At no stage do we move backwards from a matched recipient to a specified supplier.
* **One path.** A projection can remove arbitrarily many distinct activations. A vertex with even a deleted direct predecessor cannot itself be removed in the same step. Its push and pop were not adjacent. This yields a bound by the number of single steps on the losses along a path. A syntactic bound on the total number removed would fail.
* **A surviving visit.** There need not be a surviving high pop immediately after the last deletion. The next visit inside the region can be an application or lookup, or the very receiving pop D. The estimate uses the frame at that visit. The new tall chain need only reach a *partner* of D. Its remaining path reaches the original B by exterior alignment.
* **Choice of finite comparison.** First fix B in the ordinary trace. Take all the prefixes before its pending descents and through B, including activity in saved closures. These are finite regardless of the rest of the trace. A common larger n reproduces **these** prefixes through B. By [the earlier argument](../notes/slot-arguments.md#the-entire-exterior-list), the addresses used to select the prefixes are available for all sufficiently large multiples n. All paths from the smaller cut are transported through this finite comparison. No compactness claim about an infinite graph is needed.
* **Can a supplier keep following X?** An independent review raised this case. Take F x = (λy.y) x and X = I under enough pending arguments. The X pop can persist at each finite expansion while the infinite unrolling never reaches the proposed context recipient. This is a useful countercheck on projection alone. F has infinitely many fixed classes. Our B is given in the ordinary run and the finite prefixes through B are fixed **first**. The larger n excludes every visit to its own terminal there. Section 2 also spells out why the site of a retained successor stays in the coloured syntax, including at a stored lookup, independently of what is in its environment.
* **Minimum slot.** The bounded alternative is at all heights up to the minimum slot of the word. Levels at larger slots may be unbounded even then. A bounded defect allows extension backwards to a path sufficiently close to the maximum at that minimum slot. Once its start is low enough, the one-sided bound on forward levels gives the result at all remaining vertices.
* **Long aliases.** The first attempted gate h t C₀ L₀ put the first row on the stack before the h lookup chain. Its first duration grows with the level. Delaying it by a single launch binder fixes this. The revised gate is used in every statement and check. With the launch, all measured durations of each fixed row agree at all tested activation depths.
* **Erasure of a stored operand.** The last P need not survive a later use. It is the value at the retained push that matters. The proof does not open or compare deleted binders. The example in §7 tests a different failed idea, opening a binding after it has already transferred control into a saved environment.
* **What changes across the two loops.** Operators change and the identity of the binding at a lookup changes. Only the indicated dispatch data and operands agree. Numerical ranks do not agree exactly. The difference at most one would be consistent with the ordinary additive comparison at periodic inputs. The result uses incidence of a particular edge and does not claim that every other imaginable test misses the example.

## Reproduction

From the root with the core library built, use

```sh
set -e -o pipefail
python3.12 -B experiments/captured-arguments/critical_check.py | diff -u results/captured-arguments/critical.json -
cd formal
python3.12 -B ../experiments/captured-arguments/critical_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

The [trace program](../experiments/captured-arguments/critical_check.py) uses Python 3.12.5 and [the shared term and closure routines](../experiments/captured-arguments/trace.py). It uses no external input or randomness. The [result](../results/captured-arguments/critical.json) records the following finite controls.

1. A second replay keeps a color on a whole input region. In 160 pairs it contracts a single designated redex whose occurrences may be copied, erased, or used through saved closures. It compares the full list of retained visits, dynamic bindings, pending frames and deliveries. Of 1,286 lost deliveries to completed pushes, 56 cross segments and 60 have their own recipient as the next surviving witness. To test permanent descents, a designated Ω stands for a known divergence consuming no existing frame. The replay truncates that segment at entry and descends directly to the top saved argument. Tests also open unused binders. No termination claim follows from the 50,000-visit cap.
2. All words of one through four vertices on slots 0 through 3 with each legal edge kind and each base at most the minimum slot give 790 cases. Explicit substitution tests the finite gate's return on a rigid name. The allocation machine tests the first pulse in each of six levels of the actual decorated identity operator. These 4,740 paths include 12,750 prescribed edges. Duration is at most nine in the tested paths and the excess rank is zero before projection. Each run has a 500,000-visit cap. The identity has infinitely many fixed classes. No collision is assumed or simulated in this test.
3. Each three-letter loop ran for 180 rounds, 17,550 visits. All 720 pushes in each run had corresponding equal inlined operands. The selected b-to-next-a insertion occurred zero and 179 times respectively. An explicit three-binding example checks that retrospective opening misses a route through a previously activated closure.

The [Lean generator](../experiments/captured-arguments/critical_lean.py) checks seven named results with Lean 4.33.1 on stdin. `allEdges` and `firstOnly` start from the recipient survival and outgoing edge assumptions. `paid` verifies the block estimate when a last region witness pays the stated suffix. `exactRank` proves agreement of the two maxima and of existence at each near-maximal length under the stated path alternatives. This is not a formalized bijection. `subpath` checks the two parts of the defect bound. `handover` and `finish` use actual untyped syntax with free variables to prove reduction through a row of dummy arguments, including arbitrarily many before and after the selected argument. `allEdges` uses no axioms, `firstOnly` uses propext, `paid`, `handover`, `finish` use propext and Quot.sound, and `exactRank`, `subpath` also use Classical.choice.

The general λ-machine simulation, comparison of paths and words, saturation and conclusions on the fixed count are ordinary proofs. No files were added to the formal library. No full formal build or publication. The three new file hashes are

```text
669ccec242289225960b4ca7a9c6c97b1b51ce0046faab460e2eb9d2a52022ff  critical_check.py
c515ecb99f1c9a36cee26be0ea4ad77a28c8ef67b4db3ad3558b616077745007  critical_lean.py
3887c37db10d2d55461a09210409381919de33252c050f77ec7e6c405f1c0c45  critical.json
```
