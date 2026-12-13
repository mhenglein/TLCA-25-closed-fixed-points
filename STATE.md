# Current state

[Q001](research/questions/Q001.md) remains open. The verified sizes are 1 and ℵ₀. We have no finite example above one and no proof that such an example is impossible.

* [C001](research/claims/C001.md) gives the endpoint results. Two source readings and a fresh replay covered the proof at 08c1079.
* [C002](research/claims/C002.md) gives an infinite family when the head variable is the first argument. The Lean proof at e61e0b8 passed 74 audits across both modules and kernel replay.
* [C003](research/claims/C003.md) reduces the entire classification to normal functions of one simple type. Only an application tree changes. The quotient bijection is explicit.
* [C004](research/claims/C004.md) proves infinite separation whenever a finite head observation distinguishes two points. It also verifies the known normal-point case in Lean. This repairs the gap in [A002](research/approaches/A002.md) for finite observations.
* [C005](research/claims/C005.md) gives the dichotomy if any solution is recurrent. A solution may have an outer binder and no normal form. For each solution of the encoded function there is also a restriction on which subterms can be avoided.
* [C006](research/claims/C006.md) proves the dichotomy if even one closed term cannot occur anywhere in any reduct of one solution. It applies to the original F and its actual solutions.
* [C007](research/claims/C007.md) proves every attainable count still occurs at the type in C003 with only nonrecurrent universal generators as solutions. This does not give an example with a new count.
* [C008](research/claims/C008.md) proves a stronger condition. Apply any closed H to a fixed number of solutions. If H gives two different classes across these tuples, every representative of every output must generate all closed terms and fail recurrence in a finite counterexample.
* [C009](research/claims/C009.md) gives an explicit infinite family when one occurrence of the argument stays at a stable position for every filling. It also proves the closed part of MPSS Proposition 4.4 in Lean.
* [C010](research/claims/C010.md) reduces the complete problem to injective functions. The existence of one ingredient uses Statman and Barendregt outside Lean.
* [C011](research/claims/C011.md) preserves every cycle while prescribing exactly one additional normal input for each selected fixed class. The partition theorem is used outside Lean.
* [C012](research/claims/C012.md) proves an infinite count for any F with a closed left inverse. The simultaneous replay lemma applies to arbitrary F.
* [C013](research/claims/C013.md) proves a uniform bound under the normal-point hypothesis in the finite case. It applies more generally to observations on periodic points.
* [C014](research/claims/C014.md) extends the generation condition to every sufficiently late iterate at Ω with one threshold for all observations that vary at every depth.
* [C015](research/claims/C015.md) proves that two fixed classes force infinitely many disjoint complete orbits. Under a finite count greater than one, infinitely many such components contain no fixed point.
* [C016](research/claims/C016.md) proves the exact finite count on an invariant range and the two laws needed to extend it. Only the restricted count has the required existence proof.
* [C017](research/claims/C017.md) gives infinitely many closed fixed classes if F has a closed λI representative. Thus a finite counterexample would have an unused binder in every representative.
* [C018](research/claims/C018.md) shows the exact normal function from C007 has just one unused binder. Every attainable count already occurs with this restriction.
* [C019](research/claims/C019.md) separates the tagged points of a two-binder function if common reducts of their outputs always give smaller common reducts of the points.
* [C020](research/claims/C020.md) verifies the decrease for the explicit classifier when the first input is unlisted. If no listed input is fixed, the count is infinite.

## Remaining scope

By the [published results](sources/README.md), C002 and C005, a finite counterexample with at least two classes must reduce to an abstraction, have no recurrent fixed point, and have no head normal form headed by the first argument. Its closed parameterized Turing family must collapse. A later head variable is still possible, as is a body with no head normal form.

For a finite counterexample with at least two classes, every reduct of every solution must be a universal generator. From there each closed term must occur as a subtree after some further reduction. The place and reduction may depend on the requested term. All solutions must also have the same finite observations. In particular, they must agree on every finite prefix of their Böhm trees. Equality of all observations does not imply β-conversion.

Suppose the encoded function has exactly r classes with 1 < r < ∞. For all but at most r indices n, each solution must have a reduct all of whose further reducts contain the specific closed redex Rₙ from C004. That reduct can depend on the index and the solution. The question is whether these conditions can coexist in a finite example.

## Integration

* [Issue 4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/4) integrated at 38fc20c after [two reviews](reviews/C002.md). Scope limited to the first head variable.
* [Issue 5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/5), base 38fc20c, proof a77dff1. [Two independent readers](reviews/C003.md) verified the reduction. A clean checkout at 3396d86 passed 112 exact declaration audits and kernel replay. The handoff releases the issue 5 paths.
* [A003](research/approaches/A003.md) shows what a finite partition would have to prove. Its proposed enumeration might put equivalent terms in different blocks. [Issue 6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/6) records the read-only attack and handoff.
* [A004](research/approaches/A004.md) shows how a normal solution can be consumed and reproduced at the same size. [Issue 7](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/7) records the independent test. C004 later proved the published normal-point theorem through finite observations.

The handoffs for issues 6 and 7 release the attempt paths. No general solution or priority claim.

## Finite observation result

[Issue 8](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/8) · Codex TLCA25 / bohm · base f7ff8f6. [C004](research/claims/C004.md) passed the clean reproduction on f7ff14d with 212 audited declarations. The [independent readings](reviews/C004.md) resolved the paper objections. All issue 8 paths are released at handoff.

## Recurrent solutions

[Issue 9](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/9) · Codex TLCA25 / recurrence · base c321a33 with 4f2b720 integrated. [C005](research/claims/C005.md) passed a fresh replay at 85def7e with 244 audited declarations. See the [review record](reviews/C005.md) and [proof](output/pdf/recurrence.pdf). All issue 9 paths are released at handoff.

## Counterexample attempt

[Issue 10](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/10) · Codex TLCA25 / labels · base 4f2b720 with 9b9cc44 integrated. [A005](research/approaches/A005.md) blocks one proposed test for deciding the classes in A003. Even a surviving subproof can arise inside an auxiliary copy of the argument. The [independent reading](research/approaches/A005.md#boundary) checked the conditional construction. No finite example has been established. Issue 10 paths released at handoff.

## Universal generation

[Issue 11](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/11) · Codex TLCA25 / generator · base 9b9cc44 with 1933734 integrated. [C006](research/claims/C006.md) passed a fresh replay at a57de0b with 285 audited declarations. See the [independent readings](reviews/C006.md) and [paper](output/pdf/generator.pdf). All issue 11 paths released at handoff. The [next result](research/claims/C007.md) tests how far those conditions go.

## A restriction that preserves all counts

[Issue 12](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/12) · Codex TLCA25 / allpoints · base 1bb86f4 with 2f97adb integrated. [C007](research/claims/C007.md) passed a fresh replay at b63328b with 322 audited declarations. The [two readings](reviews/C007.md) cover the [paper](output/pdf/allpoints.pdf) and the Lean proof. All issue 12 paths released at handoff. [Issue 13](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/13) separately tests a construction on equivalence classes of numbers.

## Computable transformations

[Issue 13](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/13) · Codex TLCA25 / numbering · base 2f97adb with 0a8f589 integrated. [A006](research/approaches/A006.md) records Shavrukov's earlier theorem for code maps and a concrete example checked by an independent reader. In the proposed construction the condition needed to extend the labels is equivalent to the β-invariance that extension should prove. No new count in pure β. All issue 13 paths released at handoff.

## Observer theorem

[Issue 14](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/14) · Codex TLCA25 / contexts · base 90c057b. [C008](research/claims/C008.md) passed a fresh replay at 76e4234 with 352 audited declarations. The [two readings](reviews/C008.md) cover the [four-page paper](output/pdf/contexts.pdf) and Lean proof. All issue 14 paths released at handoff. [Issue 15](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/15) tests the limit of this condition on solutions that never expose an abstraction.

## Limits of the observer test

[Issue 15](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/15) · Codex TLCA25 / inert · base 90c057b with 88102e5 integrated. [A007](research/approaches/A007.md) gives a mathematical obstruction to always selecting an observer as in C008. It uses a function already known to have infinitely many closed fixed classes. All issue 15 paths released at handoff. [Issue 16](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/16) tests a direct separation argument.

## Stable positions

[Issue 16](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/16) · Codex TLCA25 / address · base 88102e5 with e5adf20 integrated. [C009](research/claims/C009.md) passed a fresh replay at 0d0f21b with 385 audited declarations. The [three-page proof](output/pdf/address.pdf) recovers the closed result of MPSS Proposition 4.4 and applies to selected occurrences under binders. See [verification](reviews/C009.md). All issue 16 paths released at handoff.

## The remaining question for the normal family

By C003 it suffices to consider G = λx y.y (x P Q), with P fixed and Q a closed code for a finite S,K,I tree. Prove that if G has two different closed fixed classes then it has a sequence of pairwise inequivalent closed solutions, or give a code with a finite number above one and classify all possible finite sizes. In this family the inputs λu v.P and λu v.u always have the same image. A single protected occurrence as in C009 would imply injectivity, so that argument cannot apply directly.

The next test is to track the recursive occurrence through **application** to P and Q. In C009 a fixed path determines one subterm of a common reduct. Here a decoder step may move, copy or erase it. A proof needs either a replacement for that uniqueness argument or a way to force exactly finitely many classes while accounting for every possible solution. The code-map construction in A006 lacks the required compatibility with β.

## Scheduling a counterexample on codes

[Issue 17](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/17) · Codex TLCA25 / stages · base 38a8219. [A008](research/approaches/A008.md) gives an exact condition for this way of ordering discoveries. Each fixed output needs exactly two input classes, every other output at most one, and no other periodic classes are allowed. This is a restriction of the proposed method. It does not follow from a finite fixed count. The construction on codes meets it, but does not produce a combinator. All issue 17 paths released at handoff.

[Issue 18](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/18) tests a different way to control equal outputs using the first projection of a pair.

## Injective functions

[Issue 18](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/18) · Codex TLCA25 / injective · base 38a8219 with 6a7ccf2 integrated. [C010](research/claims/C010.md) uses a single published partition theorem to turn any F into an injective H with the same fixed and periodic classes up to bijection. Starting with a constant gives an injective H with exactly one periodic class. The [paper](output/pdf/injective.pdf) proves existence mathematically. [Lean](formal/FrontierResearch/Injective.lean#L109) takes the precise conclusion of the partition theorem as an explicit hypothesis. Replay at 75dfc64 passed 424 audited declarations and the [review record](reviews/C010.md) states the scope. All issue 18 paths released at handoff.

## Current target

It suffices to start with an injective closed H and two inequivalent closed solutions of H X =β X. Either produce a sequence of pairwise inequivalent solutions or give a finite example and determine all remaining possible counts. The simpler question whether injectivity alone forces infinitely many solutions has a negative answer by C010.

The next test uses a second fixed point to try to turn a collision between tagged solutions into an equality H M =β H N with M and N known to be inequivalent. A proof must account for reductions under binders and the way a common reduct obscures whole applications. C009 gives this control from syntax. C010 proves that a left cancellation law alone does not give such a position.

## Cancellation and an internal left inverse

[Issue 19](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/19) · Codex TLCA25 / cancel · base 9699a4a. [A009](research/approaches/A009.md) tests cancellation on both substitution records. There is an actual collision at the decoder on distinct normal inputs. The substitution records have only been combined for fixed inputs so far. Next retain the generation of each marked site and test a stronger assumption, a closed J satisfying J(H X) =β X. The cancellation test had an independent reading. The new proof plan still requires its own check. All issue 19 paths released at handoff.

## Permuting coordinates

[Issue 20](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/20) · Codex TLCA25 / orbit · base 9699a4a with 6dbb980 integrated. [A010](research/approaches/A010.md) gives a product formula for every positive iterate when each output coordinate depends on at most one input coordinate. For constant coordinates and selectors the only counts are one and infinity. The independent reader checked the rotation argument. All issue 20 paths released at handoff.

## Normal inputs at fixed points

[Issue 21](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/21) · Codex TLCA25 / anchors · base 9699a4a with 0d5c756 integrated. [C011](research/claims/C011.md) can give any finite list of fixed classes one extra normal preimage each, while preserving all cycles. For A008 this leaves exactly the need for the desired finite count with no longer cycles. Two readers checked the [paper](output/pdf/anchors.pdf) and [formal implications](formal/FrontierResearch/Anchors.lean#L132). The partition existence step is external. [Fresh replay](reviews/C011.md) at 9fca961 passed 457 audits. All issue 21 paths released at handoff.

## Simultaneous replay and left inverses

[Issue 22](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/22) · Codex TLCA25 / probes · base 0d5c756 with dbecfef integrated. [C012](research/claims/C012.md) proves the stronger replay statement proposed in A009 and uses an actual left inverse to separate all the tags. A single observer must pass both tests. The [paper](output/pdf/probes.pdf) and [Lean proof](formal/FrontierResearch/Probes.lean#L344) received separate readings. [Fresh replay](reviews/C012.md) at 142b302 passed 493 audits. All issue 22 paths released at handoff.

In a finite counterexample the injective form given by C010 would lack a closed left inverse. Its tagged solutions would satisfy the two simultaneous equations for all sufficiently high iterates. [Issue 23](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/23) tests the implication for observers on periodic points.

## A bound on all inputs

[Issue 23](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/23) · Codex TLCA25 / tail · base dbecfef with e04dc91 integrated. [C013](research/claims/C013.md) shows that if F has a normal fixed point, then either it has infinitely many closed fixed classes or one positive iterate is constant on **all** closed inputs. The [paper](output/pdf/tail.pdf) and [Lean proof](formal/FrontierResearch/Tail.lean#L222) cover recurrent or incomplete observations of points with two levels of arbitrarily long histories. [Two readers and fresh replay](reviews/C013.md) checked the argument and 526 declarations at 6381189. All issue 23 paths released at handoff.

The predecessor for the second replay must be chosen after the cut depth. [Issue 24](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/24) tests whether starting at Ω can remove this requirement.

## Starting at Ω

[Issue 24](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/24) · Codex TLCA25 / openiters · base e04dc91 with 0ef4bc1 integrated. [C014](research/claims/C014.md) proves the generation condition after finitely many iterations on Ω. It gives one threshold for all observations that vary at every depth. A failure at arbitrarily large depths gives an explicit sequence of pairwise inequivalent fixed points. [Two readings and fresh replay](reviews/C014.md) cover the [paper](output/pdf/iterates.pdf) and 552 audits at ba73ba8. All issue 24 paths released at handoff.

It remains possible under these results that every solution and every late iterate satisfies the tests, with a finite number of fixed classes greater than one. [Issue 25](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/25) tests whether delaying identifications can protect a finite set of proposed solutions.

## Delayed choices

[Issue 25](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/25) · Codex TLCA25 / delay · base 0ef4bc1 with 8da6694 integrated. [A011](research/approaches/A011.md) gives an eight-name diagram where all inversions succeed using earlier steps but the two candidate classes still merge. A separate reader reviewed the distinction between requests and discovered equalities. The diagram is abstract. Whether a real proof in λβ would allow a stronger test is open. All issue 25 paths released at handoff.

[Issue 26](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/26) tests whether two fixed classes force infinitely many disjoint orbits with predecessors, and whether they can give actual new fixed classes.

## Disjoint complete orbits

[Issue 26](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/26) · Codex TLCA25 / histories · base 8da6694 with 3abca71 integrated. [C015](research/claims/C015.md) shows that two distinct fixed classes force infinitely many disjoint orbits that extend indefinitely backwards. Under a finite count greater than one, infinitely many of their components must avoid all fixed points. [A012](research/approaches/A012.md) implements the required certificate tests in the calculus. [Two readings and fresh replay](reviews/C015.md) checked the [paper](output/pdf/histories.pdf), [Lean proof](formal/FrontierResearch/Histories.lean#L487) and 663 audits at c2131c5. The example of an injective lift of a constant uses an external partition theorem. The orbit results are unconditional. All paths for issues 26 through 30 released at handoff.

It remains to force a component outside any proposed finite list to contain a new fixed point, or to realize a combinator for which only the proposed fixed classes occur.

## Decoding tagged terms

[Issue 31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/31) · Codex TLCA25 / decoder · base 1f88c62. [A013](research/approaches/A013.md) tests whether the two expansion rules and recognition at a fixed stage can make the labels of A006 coherent. They give no successor law for the output. An example quotient of λx z.z x has exactly n fixed values for any n ≥ 1. Visser's theorem excludes a proposed realization on closed terms for this entire family. The [review](reviews/A013.md) covers the scope of the obstruction. All issue 31 paths released at handoff.

The unresolved case is still a finite fixed count above one for β alone. A narrower test for the counterexample route would assign labels to proofs of fixedness, requiring invariance under changing the representative. The label must survive even if an equality joining two previously separate groups is discovered later.

## Proof labels

[Issue 32](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/32) · Codex TLCA25 / words · base 1f88c62 with 2686d2b integrated. [A014](research/approaches/A014.md) turns a given labelling of fixedness proofs into group words on single contractions and recovers the labels from their products. If the labels differ, the rule must sometimes depend on arbitrarily distant enclosing applications. Even a partial classifier correct on the fixed terms must fail to halt anywhere on infinitely many disjoint complete orbits. See the [review](reviews/A014.md). All issue 32 paths released at handoff.

This leaves the key problem in [Q001](research/questions/Q001.md). A finite count above one would give a separating algorithm by searching for conversions to a finite list. Proving that every effective invariant on proofs is constant would suffice to exclude it. A nonconstant invariant alone would not give an upper bound.

## Timing a fixed proof

[Issue 33](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/33) · Codex TLCA25 / clocks · base e3eaec9. For L = λx z.z x, [A015](research/approaches/A015.md) computes a positive rational rate when an open pattern repeats with changed arguments. A fixed class may have no representative that repeats literally under a positive number of layers. The timing label is partial. Its coverage on all fixedness proofs remains open. See the [independent readings](reviews/A015.md). Issue 33 paths released at handoff.

[Issue 34](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/34) investigates restricting the same L to an invariant range and obtaining a map on all inputs.

## An invariant range

[Issue 34](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/34) · Codex TLCA25 / involution · base e3eaec9 with 8231ca8 integrated. For any positive n, [A016](research/approaches/A016.md) gives a closed P whose range is invariant under L = λx z.z x and has exactly n L-fixed classes. All other classes there have period two. This uses the published partition theorem. The range restriction is essential. A computable retraction on codes works, but the construction does not produce a closed retraction. Neither commutation with L for n > 1 nor a computable choice of preimages is possible. See the [review](reviews/A016.md). All issue 34 paths released at handoff.

The earlier review requested a check of the two argument positions under pending binders. C016 below resolves that proof obligation.

## Closed retraction criterion

[Issue 35](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/35) and [issue 36](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/36) · Codex TLCA25 / slots and swaps · base da50424. [C016](research/claims/C016.md) uses one diagonal and n selected transpositions for n+1 fixed classes. The [proof](output/pdf/slots.pdf) needs the published kernel theorem for existence of C. The [Lean proof](formal/FrontierResearch/Projection.lean#L130) separates this premise from existence of a retraction. [Two independent readings and fresh replay](reviews/C016.md) checked the result, including 725 axiom inventories at bc0186c. All issue 35 and 36 paths released at handoff.

The missing step is to realize the partition and the two laws simultaneously, already for n = 1. That would give exactly two closed fixed classes. Ruling out that step would exclude only this construction.

## Simultaneous construction

[Issue 37](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/37) · Codex TLCA25 / joint · base 7c3a4aa. [A017](research/approaches/A017.md) produces a closed retraction but a program fixed point can collapse every label. A different construction preserves exactly the desired equalities while moving to a new range. The positive stages are pairwise disjoint. A closed inverse on one successive range, or a periodic parameter preserving the required distinctions, would suffice. Neither is proved. [Two readers](reviews/A017.md) checked both constructions. All issue 37 paths released at handoff.

## Adding equations

[Issue 38](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/38) · Codex TLCA25 / extension · base 7c3a4aa with 11fdb1a integrated. [A018](research/approaches/A018.md) gives an enumerable extension of an enumerable theory preserving any listed enumerable family of inequations. The extension has the dichotomy for every closed F. For a chosen F with a nonfixed input, the extra witnesses for a surviving distinct pair can all fail the original equation. The [source notes](sources/README.md#extending-an-enumerable-theory) credit the earlier existence result. See the [review](reviews/A018.md). All issue 38 paths released at handoff.

## A two-sided chain

[Issue 39](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/39) · Codex TLCA25 / guard · base 11fdb1a with 22cef3f integrated. [A019](research/approaches/A019.md) gives the exact restricted count on pairwise disjoint ranges indexed by **all integers**. A direct link between two levels can still lose all distinctions, even when later checks stop. The [independent checks](reviews/A019.md) cover the two different constructions. No closed inverse or periodic faithful parameter has been obtained. All issue 39 paths released at handoff.

## Searching for preimages is optional

[Issue 40](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/40) · Codex TLCA25 / peaks · base 22cef3f with cc5f89a integrated. [A020](research/approaches/A020.md) imposes two return links on every tag. Any enumerable extra links can hold at a fixed program index, including collapse to one value. Even exact equality on data would require a separate proof that every symmetric component contains data. See the [review](reviews/A020.md). All issue 40 paths released at handoff.

## A retraction with proper exchanges

[Issue 41](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/41) · Codex TLCA25 / passive · base cc5f89a with 9aa942f integrated. [A021](research/approaches/A021.md) gives a nonconstant closed retraction into the two-slot terms. The exchange on its range has infinitely many proper two-cycles and infinitely many fixed classes. No nonconstant retraction into these terms with exchange-invariant range can include even one recurrent slot. The [review](reviews/A021.md) covers the two arguments separately. This leaves the desired return in A019 open. All issue 41 paths released at handoff.

## A nonerasing representative suffices

[Issue 42](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/42) · Codex TLCA25 / relevant · base cc5f89a with 13b2716 integrated. [C017](research/claims/C017.md) exhibits a full sequence of closed solutions. A marker is an application headed by Ω with a single unused binder in its argument. Every copy can be identified after further reduction. This also explains the infinite count for the particular example in A021. See the [two readings](reviews/C017.md). All issue 42 paths released at handoff.

## One unused binder

[Issue 43](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/43) · Codex TLCA25 / oneerase · base 9aa942f with 2381cad integrated. [C018](research/claims/C018.md) counts the binders of the existing C007 output and retains its exact representation of the full problem. C003, C007 and C017 are unchanged. The single unused binder can be copied during evaluation. See the [two readings](reviews/C018.md). All issue 43 paths released at handoff.

## A specific range is not a retract

[Issue 44](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/44) · Codex TLCA25 / exposed · base 2381cad with feecb79 integrated. [A022](research/approaches/A022.md) rules out the second C016 law for the explicit classifier of Statman and Barendregt on the specified pair partition. Two normal pairs suffice. The [review](reviews/A022.md) covers the head steps, hidden terms and scope. C016 is still a valid conditional statement for other classifiers. A019 uses additional tag links. All issue 44 paths released at handoff.

## Transport without a closed inverse

[Issue 45](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/45) · Codex TLCA25 / barrier · base feecb79 with ffaea00 integrated. [A023](research/approaches/A023.md) constructs a two-sided chain as in A019 for which no nonempty composition of its transports can be reversed by a closed term. Two labels already witness the obstruction. This does not exclude a periodic parameter for another construction or a different retraction. See the [independent checks](reviews/A023.md). All issue 45 paths released at handoff.

## The explicit sparse classifier

[Issue 46](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/46) · Codex TLCA25 / offblock · base ffaea00 with 5835ae2 integrated. [A024](research/approaches/A024.md) gives infinitely many exact d-cycles at every d ≥ 1 for the explicit C016 maps P and L after P with the direct sparse enumeration. For C itself it suffices that no Cᵈ-fixed class is listed. This still leaves the listed case in A003. See the [independent readings](reviews/A024.md). All issue 46 paths released at handoff.

## Smaller common reducts

[Issue 47](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/47) · Codex TLCA25 / shorten · base ffaea00 with afa9ec1 integrated. [C019](research/claims/C019.md) proves a sufficient condition for infinitely many fixed classes using an exact reduction endpoint. The [two-page proof](output/pdf/shorten.pdf) and [checks](reviews/C019.md) distinguish a smaller common reduct from a smaller equivalent term. All issue 47 paths released at handoff.

## Reading a closed input in a Plotkin term

[Issue 48](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/48) · Codex TLCA25 / payload · base 724fea7 with 56b5dab integrated. [C020](research/claims/C020.md) covers arbitrary closed list parameters, including a constant list and lists of Church pairs. [The paper](output/pdf/payload.pdf) and [two readings](reviews/C020.md) explain why unrestricted recovery fails on two listed inputs. This does not give two fixed classes with finite total count. All issue 48 paths released at handoff.

## A list with exactly n fixed classes

[Issue 49](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/49) · Codex TLCA25 / numeral · base afa9ec1 with d7af56e integrated. For every n ≥ 1 the explicit classifier of [A025](research/approaches/A025.md) has exactly n pairs of inputs with a shared output. These outputs are the n listed fixed classes. The same map has infinitely many other fixed classes and infinitely many cycles of every positive period. This settles the seed test in A003 for this particular list. Its coverage fails. See the [two reviews](reviews/A025.md). All issue 49 paths released at handoff.

## When a component first contains two literal outputs

[Issue 50](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/50) · Codex TLCA25 / rounds · base 56b5dab with 41831bb integrated. [A026](research/approaches/A026.md) makes the earlier pointers in A017 precise and gives an equivalent condition for keeping the desired equality relation. An upper bound on each individual join cannot be reused on a whole connecting path. The [review](reviews/A026.md) distinguishes finite graph stages from the running time of a program. The condition is unproved for the needed index. All issue 50 paths released at handoff.
