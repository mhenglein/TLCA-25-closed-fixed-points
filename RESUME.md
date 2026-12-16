# TLCA 25 · Research handoff, 16 December 2026

[The original question](research/problem.md) is open. Can one closed operator have a finite number of closed β-fixed classes greater than one? Two examples of fixed points for an operator establish a lower bound only.

The [main revision](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) is b93cc68. This archive extends [d1f0b81](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/d1f0b817800df9e3bebae737e8ed93fcae6b7c3b) with two released checkpoints. Its base predates the reset. Keep it off main and follow the Global Attack Board on main.

## What changed at 19:34 GMT

**The proposed cutoff loses the upper bound.** The original two-list draft still has separate arguments for at most two classes and for distinctness on different operators. Neither of the tests below gives both bounds for one operator.

* [Stopping the first list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7781978973) at [76ce7c3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/76ce7c328df49a801301d39747f4d1bd414c6672) leaves infinitely many fixed classes under the stated printing convention. The intended two may still coincide. A separate [complexity result](notes/stopping-printers.md#5-how-much-can-a-positive-schedule-express) gives Π₂-completeness of deciding whether a closed operator has at most k fixed classes, for every fixed k ≥ 1. Its hardness argument uses only one or infinitely many classes. It does not realize a new finite count. [Review and controls](reviews/stopping-printers.md).
* [Reversing the comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7782727717) at [1a77c2e](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/1a77c2eed6858b2561cd71f8981d355f9ed74f82). The [counterexample](notes/reverse-printers.md) identifies the specified probe families while retaining an injection of other fixed points. Success on the probes alone cannot establish exhaustion. [Review and controls](reviews/reverse-printers.md).

**Next test on [issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7782932659).** Check whether a single open term can detect loss of input dependence after some number of iterations. Verify the [proposed equivalence](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7783223036) under local binders and test it on divergent inputs. Separate eventual erasure from any claim of a uniform time bound.

**Checks.** Both Python traces matched the recorded fixtures and all listed digests matched. Lean 4.33.1 checked escape and reverseProject through stdin with matching cached import sources. The complexity classification and the full counterexample are ordinary arguments, outside these two Lean checks.

## What changed at 18:27 GMT

**The upper bound and separation still concern different operators.** The unrestricted version has at most two fixed classes. The restricted version keeps the two targets distinct under the earlier gate assumptions. No single version has both bounds.

* [Stored keys](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7779897453) at [7eea5a6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/7eea5a6c746865bd5878b7556a1cc8c4b4262ac5). The [argument](notes/stored-keys.md) allows arbitrarily long return paths if the contractions cannot specialize to the specified operation. Two controls rule out extending this reasoning on path length alone. [Review](reviews/stored-keys.md).
* [Tracking a particular key](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7780571428) at [9ce06e1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/9ce06e1a23d137dc0aeaa39b355ebad9b397932e). For a merger in the modified unrestricted construction, a charged cycle must reach a key and the open replay must fail for that key. The [two tests](notes/key-projection.md) leave open whether a shared source can force both conditions. [Review](reviews/key-projection.md).
* [Changing factors](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7781225974) at [4d04e25](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/4d04e258d7b32b8469938ed8660ed4b7c997500b). The [permutations](notes/factor-loops.md) from one such family would act trivially on a two-element fixed set. The example where a selected point moves has infinitely many classes. [Review](reviews/factor-loops.md).

**Earlier test on [issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7781283855).** What happens if a detected equality stops new links? Check the [proposed infinite family after a cutoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7781405560), including whether the comparison stays within budget and whether the second list can retain its default field. This test is ongoing.

**Checks.** All three traces matched the JSON fixtures. Recorded hashes in the first two reviews matched. Lean 4.33.1 checked noFree, nextIndex, safe and mixed through stdin with cached imports and matching sources. These verify specific implications. The complete list construction and the general count remain outside the Lean evidence.

## What changed at 17:29 GMT

**The bounds apply to different operators.** The [two-list argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7779093724) at [5b62bb3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/5b62bb33b468b5dfdedd590045f98079cdcc3492) gives two versions.

* With unrestricted negative trials, [§1](notes/key-feedback.md#1-the-two-lists-and-the-upper-bound) places every closed fixed term, including divergent ones, in P or S. These classes could coincide. Showing that the two keys differ for this operator would establish exactly two.
* With only direct returns and the default trial, the separation argument uses the earlier gate and cut results. It excludes extra classes only for the specified returns. Changing the trials changes the operator, so this separation cannot be combined with the first bound. See the [review and outstanding dependencies](reviews/key-feedback.md).

The [shifted-call argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7778182857) at [b2979eb](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b2979ebbb5e1f5bae8f3ae412dbeccc40352473d) gives a [test on two specified reductions](notes/shifted-calls.md). It leaves open how to constrain all calls on one walk at once. [Review and controls](reviews/shifted-calls.md).

**Earlier test on [issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7779142045).** Bound the work on stored keys after each forward split. The [current estimate](notes/key-feedback.md#7-the-remaining-cost) accumulates the length of the right path at each repetition. Test whether the lists themselves prevent this growth. The [proposed obstruction for another operator](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7779575693) has no bearing on the count here without a transfer argument.

**Checks.** Both traces reproduced the recorded JSON and all listed digests matched. Lean 4.33.1 checked whole, stretch, fields, conflict and extracted through stdin, with cached project imports where needed. The counting and separation arguments are ordinary proofs in a draft. The dependencies have yet to receive a full independent audit.

## What changed at 16:28 GMT

* [Prescribed outputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7776571917) at [a413b5a](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/a413b5ab31c25f97388469cff78e5a478eb1f754). Under the earlier gate assumptions, the [row construction](notes/prescribed-outputs.md) recognizes a sequence of marked classes. If a closed program returned A on k designated classes and B everywhere else on the promised inputs, the resulting operator would have exactly k + 1 fixed classes. No such program is known. The note rules out certain choices of outputs and certain variants of the construction. [Review and controls](reviews/prescribed-outputs.md).
* [Two inert inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7777436574) at [48bdc6f](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/48bdc6f6d599af9a95b9f659643edd1e7643e78f). The [join argument](notes/inert-coverage.md) gives a sufficient condition for infinitely many fixed classes when a closed fixed point has no abstraction reduct. The operator must leave its input uncovered in the sense of the note, and a bound on independent head reductions must hold in one presentation. The proof leaves the unbounded case and covered inputs open. [Review and controls](reviews/inert-coverage.md).

**Earlier test on [issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7777516139).** Can the same pair of finite reductions sustain arbitrarily long shifts on a single walk? Test the [pending arguments](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7777876970) against deletion patterns. Combining events from incompatible walks can give a false positive.

**Checks.** Both Python traces reproduced the JSON fixtures and all recorded source and output digests matched. Lean 4.33.1 checked feedback, exclude, antichain and window through stdin, using cached project imports with matching sources where required. These are conditional results. The full constructions and the join theorem remain ordinary arguments.

## What changed at 15:29 GMT

* [Reversal on a finite fixed set](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7774432314) at [b91bb6b](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b91bb6b4ff88f114c7b993394eba0f998ac6baa6). Given an exhaustive finite cover of fixed classes, applying the [specified reversal](notes/reversal-powers.md) twice sends every fixed input to the same class. A general argument would still need a way to distinguish an arbitrary pair at finite count. [Review and Lean check](reviews/reversal-powers.md).
* [Shortest paths](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7775519641) at [a5747bd](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/a5747bd8c41d7ff0ba407c258ac286f272c353c4). The [one-field examples](notes/history-cycles.md) have arbitrarily long shortest paths despite short local comparisons. No total computable bound from these comparisons alone covers every positive instance. Additional proofs identifying the printed ends fall outside this obstruction. These examples have infinitely many fixed classes and leave the §94 candidate unresolved. [Review and controls](reviews/history-cycles.md).

**Earlier test on [issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7775717516).** Can one closed program return A on one isolated fixed class and B on all other promised inputs? Check the [proposed obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7776043869) for programs with finite image on the union of rows. A restriction for that family would leave other constructions open.

**Checks.** Both Python traces matched their recorded JSON, covering 14,776 and 1,804 contractions respectively. With cached imports and matching sources, Lean 4.33.1 checked the square theorem given a finite cover and the depth bound for individual contractions. The computability argument remains an ordinary proof. No exhaustive finite cover is supplied.

## What changed at 14:31 GMT

* [First-exit scores](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7772623479) at [5fa09c1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/5fa09c107610b085c151b5e8d1c443b699b6e8e7). In the [counterexample](notes/exit-scores.md), one β step between terms in the same fixed class changes a score by an amount that can encode halting. The correction for additional children cancels. This defeats the proposed score before separation. The earlier recognition result assumes separation and still stands. [Review](reviews/exit-scores.md).
* [Recursive blocks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7773413337) at [e409cc5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/e409cc5a6861d102b3833dd1ca0cbbb24dc1e8ab). The [block test](notes/splitting-heads.md) allows a choice of exactly two classes within the proper-divisor widths of a prefix of length L. Width L itself forces infinitely many fixed classes. The unrestricted count for this family is therefore infinite. [Review](reviews/splitting-heads.md). Three references in this note and its review point directly to the [conditional A150 source](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e409cc5a6861d102b3833dd1ca0cbbb24dc1e8ab/notes/exceptional-row.md) because that work is [on hold](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-7716696373) and absent from this archive.

**Earlier test on [issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7773557540).** Can applying a reversal twice distinguish two points of a finite fixed set? The [current argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7774007801) varies the argument of a shared application in one construction. Test whether this works at arbitrary depth, including shared continuations. A general answer would still need a way to obtain a distinguishing action.

**Checks.** Both Python traces matched the recorded JSON exactly. Lean 4.33.1 checked partialSum, support and restrictReturns through stdin. These check coefficient identities and a conditional counting lemma. The full constructions and their mathematical consequences remain ordinary arguments.

## What changed at 13:31 GMT

* [First use of an input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7771291350) at [7861df5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/7861df59ef1798c37539853a73d6f4c068815d43). If there are finitely many fixed classes, the [first-call argument](notes/first-demand.md) bounds how long dependence can persist on a sufficiently deep path whose pending operands normalize. Their costs can vary across paths. Losing observable access would still leave hidden β differences. [Review and controls](reviews/first-demand.md).
* [A limit of finite prefixes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7772046711) at [eabc0b9](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/eabc0b9c16b12d0a67c2c5a8c6f3e8ed6c3422af). The [stream example](notes/printer-prefix.md) has infinitely many fixed classes even though open proofs at every finite cut certify only S. It defeats the proposed induction under the earlier-end hypothesis. This is a different operator from the §94 candidate. The count for that candidate remains unresolved. [Review and controls](reviews/printer-prefix.md).

**Earlier test on [issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7772301825).** Check whether the depth of first arrival at a protected call can be used before separation. The [proposed obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7772405200) changes many coefficients with one contraction. Test whether the corrections for later entries can cancel the change, and verify separation from S. This investigation is ongoing.

**Checks.** Both Python traces matched the recorded JSON exactly. With matching import sources and cached modules, Lean 4.33.1 checked pullSlot and cutRun through stdin. Both report only propext and Quot.sound. These cover a parallel reduction argument and replay along a supplied marked path. The general first-call argument and the stream construction remain ordinary proofs.

## What changed at 12:29 GMT

* [Recognition on fixed inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7769200005) at [2e0cb75](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2e0cb7532e2eba9c056ccd0897d2d551f4351b71). Assuming the earlier construction and separation proofs, the [interval test](notes/gate-intervals.md) recognizes P given any closed fixed point of the §94 operator, including divergent terms. A rejection leaves S and every possible extra class unresolved. For the modified construction the exclusion works when comparison cost W is at most the number of levels m. No general bound for W greater than m follows. [Review](reviews/gate-intervals.md).
* [Count for a restricted family](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7769814549) at [e025f7f](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/e025f7f579522a422eca20956561befda85177a3). The [pointwise argument](notes/power-change.md) assumes F X c = M(c, X c) for all closed X at a fresh c and the protection condition on a positive iterate. It gives one or countably many fixed classes, with an injection in the infinite case. There is no proof of these hypotheses for the candidate or arbitrary operators. [Review](reviews/power-change.md).
* [First disagreement](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7770356869) at [6ad46be](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/6ad46be169bd55cc2eb0c2e5e176fc3fb39a3699). The [counterexamples](notes/first-disagreement.md) defeat two proposed shortcuts. Do not repeat that test without an argument combining bounded syntax with minimum depth for the actual construction. The second control identifies P and S, so it supplies no extra solution. [Review](reviews/first-disagreement.md).

**Earlier test on [issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7770460032).** Try the [two-variable factorization](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7770709286) at successive calls. Can the first demanded input keep moving into a deeper operand? Check repeated stacks and hidden divergent arguments. A bound on one path still leaves the global argument open.

**Checks.** All three Python traces matched the recorded JSON byte for byte. Lean 4.33.1 accepted the four focused stdin checks covering interval bounds, recovery of a function from application under an avoidance hypothesis, and minimum costs. The recovery check used cached imports. These checks leave the ordinary proof arguments and the earlier construction outside the formal evidence.

## What changed at 11:29 GMT

* **[Issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7767870125).** The [growing register test](notes/opaque-key.md) at [a931951](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/a931951400ac5e0a1fd8f9f7e23abad9ee36c286) realizes the escaping path in S, one of the two known classes. A stored label can survive even when the entire register is replaceable. Escape alone cannot distinguish a third class. See the [controls and review](reviews/opaque-key.md).
* **[Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7768496618).** The [interval argument](notes/exit-diamond.md) at [765fb06](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/765fb06b910bac6bfa6032cd0ae90a791c1c556b) decides finite exit under an open commutation law. Given the two reductions in (1), a finite output has length at most one plus the maximum right depth to x in U. This rules out an undecidability argument on that promise. The [review](reviews/exit-diamond.md) separates the general interval argument from the consequences that rely on the earlier construction.

The test of the closed payload is continued in the 12:29 entry above.

**Reproduction.** Both Python traces matched the JSON fixtures byte for byte, with 405 and 33,000 contractions respectively. All six abstract Lean 4.33.1 checks in the reviews passed through stdin. They check descent, coverage and interval lemmas. The machine argument, the earlier construction and the total fixed-point count are outside that formal evidence.

## [Issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150) · Can there be a third class?

The [candidate](notes/overnight-coupled-r2.md#94-forcing-the-entire-program-and-a-copy-of-the-fixed-point) from [17d16f1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/17d16f16c92004b8d452559516f180c16d493237) gives two distinct classes. Sections 94–95 constrain any third. Section 96 remains a draft.

1. [Forward tracking](notes/labelled-cut.md) at [2ec44f8](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2ec44f81fa3331d3efd6de0d020d4a7bd8f9f7e9) gives a labelled cut on a supplied route with sufficient margin. A common reduct alone is insufficient. [Controls](reviews/labelled-cut.md) cover duplication, buried marks and a finite test on reachable histories. The missing step is to force such a comparison from an arbitrary third solution.
2. [Persistent labels](notes/masked-returns.md) at [40aaf03](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/40aaf0379784e929b05fa48fcde7496e03fa9035) give a necessary escape condition under the stated printer and display assumptions. Distinct open terms may still specialize to one closed class. See the [review](reviews/masked-returns.md).

## [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · Periodic returns

The [protected-class argument](notes/protected-class.md) at 35fc2a5 concerns one classifier. The [period argument](notes/period-roots.md) at [8dc6b29](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/8dc6b292fa389d6daf0f81936648dd1e1b938803) lifts rotations to genuine closed cycles under the open reader laws, without bounding surviving copies. [Review and controls](reviews/period-roots.md) distinguish the ordinary argument from its formal iteration lemma.

**Earlier proposal.** Replace the open laws by observations of actual fixed inputs. Check whether a hidden child or substituted value can be called before the required prefix is exposed. Two arbitrary fixed classes alone do not supply the open laws.

## Earlier checks on periods and label tracking

All three Python traces matched their recorded JSON byte for byte. Lean 4.33.1 checked the four conditional statements in the reviews through stdin. They cover abstract iteration, two arithmetic implications and the quantifier step for persistent labels. The general lambda calculus argument, the printer hypotheses and the total count remain outside these checks.

## Earlier checks on the protected class and candidate

* The combined draft passed 43 infrastructure tests. The protected-class trace matched the fixture byte for byte, including 410 contractions.
* The Lean 4.33.1 stdin block in the protected-class review passed using the existing compiled imports. It checks three conditional lemmas, with only `propext`, `Classical.choice` and `Quot.sound` across the reports. It does not certify the general fixed-point count.
* [Program gate](experiments/overnight-coupled-r2/program_gate.py) and [recursive call](experiments/overnight-coupled-r2/clean_call.py) passed their finite controls. No full formal build or independent verification of section 96 was performed.

Respect the exploration freeze. Use stdin for focused Lean checks. Keep the pre-reset library, this resumption file and speculative proofs off main. No new Lean files, LaTeX or PDF builds.
