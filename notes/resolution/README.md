# Counting all closed fixed points

**TLCA 25 is open.** The [question](../../research/problem.md) asks which
counts occur for a single closed F under pure β. A constant function has
one fixed class. The identity has countably many. No work indexed here
settles whether a finite count greater than one can occur.

A useful test for a proposed answer is to try the count two. Choosing an
operator that gives two answers on every fixed-point combinator can still
leave infinitely many other fixed points. Requiring two operators to agree
on a common program can exclude those extra answers, but then there are two
requirements. The missing upper bound concerns **every closed solution of
one equation**, including terms with no head normal form.

## Where to start

Use the [December 26 issue map](integration/dec26.md) for priorities, the
[16 single-use](../../research/claims/C033.md) and [24 two-call](../../research/claims/C035.md) size-15 proofs, the [three size-13
proofs](../../research/claims/C034.md) and the scope of the census checks.

| Question | Current result in the working notes | What remains |
| --- | --- | --- |
| Can a finite list of fixed-point choices settle the count? | [One operator](canonical-spectrum.md) can have any prescribed positive finite number of answers even on the whole tested class of choices. The constructed operator has infinitely many fixed classes. [Two tests](paired-spectrum.md) restrict the answers of a common program further. | Prove coverage for one operator or produce more solutions outside the chosen class. |
| Can the input stay visible in every open power after two labelled calls coincide? | [A single such equality](persistent-cuts.md) then forces arbitrarily many distinct saved arguments to be read across a common cut in one of two orders. | Can a single pair of reductions support such groups at every scale? |
| What if even a hidden input escapes every finite root-active covering? | [One comparison at two inert inputs](binding-order.md) must move arbitrarily many independent bindings carrying the same later occurrence on one infinite walk. | Can these movements persist with no fixed binding to control them? |
| Can separate finite computations supply all the reads? | [Deep paths recur with bounded gaps](binding-suppliers.md) at each fixed depth. The comparison must also move arbitrarily many disjoint copies of a whole [infinitely branching tree of reads](binding-trees.md). | Can two finite reductions move such a tree with no fixed binding on the walk? |
| Can the moving trees have unrelated targets? | [The matching fixes every minimal choice](fixed-choices.md). For each choice, [the common target test](binding-choices.md#6-a-power-preserving-g) now applies to the original matching. | Can the two reductions meet this test for every choice while the distinguished label escapes? |
| What has to happen inside the two reductions? | Each path meets [separate requirements on the body and argument](opposite-blocks.md). At least one path must [meet both at one copying step](earliest-call.md). | Is that same combination necessary on each path? |
| Which copies must actually be used? | The [first different address](first-choice.md) can arise through [two different calls](between.md). Choosing the [earliest different use](earliest-call.md#2-a-finite-comparison-at-two-cuts) forces a single call supplying both copies. For any n, every sufficiently late eligible mark needs n such witnesses from different earlier segments. | Can two fixed reductions sustain the repeated choices with the same earlier calls against every later mark of a subsequence? |
| Can we prescribe the reduction before finding the two paths? | With an uncovered collision, [every block of k full rounds](prescribed.md) needs a repeated call, where k is the larger original number of parallel rounds. The bound holds at every offset. | Can we force arbitrarily long gaps? [A covered control](rounds-test.md) has a syntactic candidate in every round whose binder is never supplied. |
| Can one detect when a power hides every input under unsolvable terms? | Under the stated collision, [one free label](cover-test.md) tests all positive powers. A finite Böhm tree at that collision suffices. | Prove the test succeeds in the unrestricted case, or exploit the surviving uncovered trace. |
| Does passing to a power introduce spurious solutions? | The proposed [overlap construction](overlapping-guards.md), [under binders](guards-under-binders.md) and [through applications](consuming-binders.md), tracks consecutive shifts. Its two maps would preserve least periods. | See the [independent review](integration/guard-review.md). The count for the resulting system remains open. |
| Can algebraic actions give a finite example? | [Invertible words](invertible-words.md) implement groups. [The test on arbitrary inputs](word-stabilizers.md) rules out a class of translations under a coverage hypothesis. [Guarded equations](lifting-word-equations.md) isolate a remaining case. | Control all fixed points, including words outside the intended group. |
| Can two proposed answers merge at the special key? | [Eight rounds](payments.md) suffice for a minimizing trial. A fixed enumeration of primitive recursive descriptions can also force merger. The [field argument](heights.md) excludes every shorter left arm at a finite minimum. | [Padding by the written proof](padded-minimum.md) rules out every minimizing trial through eight left rounds and preserves off-key coverage. Can a longer proof change from the original input to a print? [Review](../../reviews/padded-minimum.md). |
| Can a short comparison be forced early? | [One-way returns](return-readers.md) admit a finite calculation. [Two-sided returns can simulate a tape machine](return-machines.md), even along the projected keys of one proof. | Use the comparison with the specific fixed point and the minimizing condition, or bypass the bound. |
| Can one find a third solution between two known solutions? | [Intermediate sets](path-retracts.md) avoid a prescribed finite list and are preserved by F. A retraction onto the whole set is obstructed. | Obtain a fixed point in such a set. Preservation by itself gives no fixed point. |

## Scope and dependencies

The [recovery review](../../reviews/recovery.md) compares four
orders of quantifiers. [One fixed class](distance.md) realizes
every recovery depth. The least [number of fresh applications](shift.md)
needed for a uniform bound can be any natural number. With
[variable selectors](reverse.md) expensive targets can be
chosen effectively. With [one decoder](labels.md#9-there-is-no-effective-choice-of-expensive-labels)
an effective choice from the canonical call would instead
force infinitely many fixed classes.

The [stopped tests](integration/stopped.md) summarize proposals that
left an obstruction in place. The free-label test above replaces an
unbounded search over powers by a question about a single recursive
term, subject to a specified collision. The scope of the transfer is
all solutions when the test succeeds. No termination or decidability
of the test is claimed.

Some proofs use material that was outside main at the integration base
[6fc6f21](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/6fc6f21876ff944854a57b7189972feb6c1d8a2c).
The notes pin the required revisions. For example, the decoder depends
on [Meeting prefix](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md)
and [Nested cuts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/nested-cuts.md).
Other references use the [universal argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/dce106aa6728b43870783176c4d4f3ebb250bf59/notes),
[captured arguments](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/4d8dfb7a09ed3217d6fbc879752a9e76ae6bd5e8/notes)
and an [archived rank investigation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/17d16f16c92004b8d452559516f180c16d493237/notes).
A link records provenance. It does not certify the argument it points to.

## How to read the evidence

These are dated research records, including failed attempts, repairs and
conditional arguments. They do not change the [claim registry](../../research/INDEX.md).
Follow later corrections linked from an earlier note. In particular use the
[directed return argument](forward-returns.md) with the corrected
[first-query comparison](first-query-order.md). The earlier
[tagged decoder](../dec22/2026-12-22-delivery.md) concerns display under
decoding, leaving the cost of repeated visits open.

The notes distinguish ordinary proofs from checks of individual lemmas
in temporary Lean sources. Hashes identify the inputs to those checks.
A hash alone cannot reproduce a missing input. The project reproduction
command covers the registered checks. The [separate Python
examples](../../experiments/resolution/) have the commands and limits in
the relevant notes. Successful finite runs leave untested cases open.
See [integration checks](integration/checks.md) for individual commands,
review coverage and the limits of the replay.

Use the [research board](../../STATE.md) and
[coordination issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140)
for current priorities. The [infinitude investigation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149)
and the [finite construction investigation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150)
track competing approaches.

## Counting, algebraic constructions and their limits

- [Prescribing the number of answers supplied by fixed-point combinators](canonical-spectrum.md)
- [Which answers can recur at two of the test operators?](paired-spectrum.md)
- [Can one equation force the paired answers by individual representations?](guarded-representations.md)
- [Prescribing all invertible operations at one projection](invertible-words.md)
- [Trying to force fixed points to be invertible](inverse-feedback.md)
- [One commutation test versus two](centralizer.md)
- [A single input bounds the words, and an obstruction to conjugation](word-stabilizers.md)
- [Removing the power without adding periodic solutions](lifting-word-equations.md)
- [Simultaneously absorbing a list of programs](simultaneous-idempotents.md)
- [Exact counts when testing loss of a free name](erasure-counts.md)
- [A conditional cycle for a test of input dependence](erasure-cycle.md)
- [Preserving the whole fixed set inside the solutions of one elementary operator](rigid-carrier.md)
- [A shared result gives comparable arguments](common-factors.md)
- [A least term for several arrows](common-output.md)
- [Retracting functions of a state](state-products.md)
- [Multiplication along a rational interval](dense-products.md)
- [Which multiplicative equations can hold on one intermediate level?](positive-products.md)
- [What an absorber hides, and how to split several fields](product-trees.md)
- [Shifting a list of factors, in order](shift-products.md)
- [A link that uses equality after evaluating a controller](two-controllers.md)

## Guarded occurrences, observations and powers

- [A single labelled term tests every power](cover-test.md)
- [Which saved arguments must be read after a common cut?](persistent-cuts.md)
- [Which bindings must carry the very same later occurrence?](binding-order.md)
- [Which bindings can supply long runs?](binding-suppliers.md)
- [Why must one comparison move an infinite tree of reads?](binding-trees.md)
- [Which infinite trees can one comparison move?](binding-choices.md)
- [Every minimal choice is fixed by the original matching](fixed-choices.md)
- [Which ambiguities are necessary when replaying a saved argument?](walk-words.md)
- [When must a copied argument apply a variable bound outside it?](copied-arguments.md)
- [How do selected uses change bottom arguments?](backwards-paths.md)
- [How short must a call be if it uses the parameter only once?](opposite-blocks.md)
- [Where do two visits first choose different copies?](first-choice.md)
- [When do two uses come from one actual call?](earliest-call.md)
- [Which input is used between two calls?](between.md)
- [Testing a single prescribed reduction and bounding the gaps](prescribed.md)
- [Removing a power with no ordered reading](overlapping-guards.md)
- [Allowing a protected term to use its enclosing binders](guards-under-binders.md)
- [A marked occurrence can supply the lambda](consuming-binders.md)
- [Erasing one name by changing a fixed point](nested-guards.md)
- [Testing the count with two inputs that have no closed names](hidden-test.md)
- [Reading a hidden argument uniformly](hidden-arguments.md)
- [Which divergent arguments can hide a recursive call?](opaque-arguments.md)
- [A check on changing the pin in the two open equations](open-axis-check.md)
- [Fixed point probes below a prescribed bound](least-probes.md)
- [Several tests on a token](multiple-arrows.md)
- [Can different histories reach different productive components?](demanded-components.md)
- [Can an increasing sequence of equational checks postpone a future release?](beta-stages.md)
- [What happens to a stationary counter in an advancing equation?](stationary-slot.md)

## Fixed classes and comparisons on paths

- [Whole retracts between fixed points](path-retracts.md)
- [A shared left inverse for all maps fixing two points](common-retraction.md)
- [Links between compositions](composition-links.md)
- [What changes when the new fixed point is a constant?](fresh-cancellation.md)
- [Does an injective lift preserve distance in reverse?](cancellation-distance.md)
- [Which recursive call is needed first?](first-query-order.md)
- [What actual reduction loops can move](forward-returns.md)
- [Two proofs for every depth](universal-loops.md)
- [A single distance at all scales between fixed classes](rational-paths.md)
- [Acting on a retract by every permutation of the anchors](permutation-actions.md)
- [What a beta proof can move](call-histories.md)
- [Invariant projections with closed sections](invariant-projections.md)
- [The price of comparing two readings of the same term](shared-readings.md)
- [What a horizontal path can never keep supplying](neutral-returns.md)
- [What a partial model can see at a fixed point](partial-tables.md)
- [Which partial tables of projections can one retract realize?](projection-tables.md)
- [What a waiting program can supply](default-histories.md)

## Reading a return and measuring a comparison

- [A returning term can run a tape machine](return-machines.md)
- [Late comparisons along a repeated head computation](return-readers.md)
- [Passing a finite reading through a two-sided join](return-tables.md)
- [A fixed comparison can distinguish every return time](changing-probe.md)
- [How late can a short reduction first succeed?](late-reductions.md)
- [How many redexes have to wait?](skipped-sites.md)
- [Can tests at changing levels protect one chosen fixed point?](moving-observers.md)
- [Charging a diagonal in a proof about a swap](diagonal-prices.md)
- [Late intervals in one conversion to a displayed route](late-intervals.md)
- [The first split of a lost interval](split-degree.md)
- [A decoder that rules out finite count](ranked-paths.md) (requires a common closed decoder)
- [How often could one comparison move the inspecting clock?](idle-spans.md)
- [One-sided readings of a free depth](directed-depth.md)
- [Recovering depth at a free input](free-depth.md)
- [What a parameter can cost on every unfolding](parameter-rate.md)
- [Two families acting on tuples](crossing-actions.md)
- [Which meetings are necessary for repeated advances?](crossing-exposures.md)
- [Do the two uses of a numeral constrain a residual pulse?](pulse-origins.md)
- [Do both readings of a meeting have to lose information?](history-orbits.md)
- [Which causal patterns can a repeated proof generate?](history-test.md)

## Recursive input, proof costs and controls

- [Testing the argument at a buried recursive call](aligned-calls.md)
- [Which calls can erase a moving argument?](all-shift-choices.md)
- [Changing recursive calls inside the condition of a selector](changing-tests.md)
- [Do reusable sets of tests suffice for coverage?](charge-obstruction.md)
- [Distinct tests across all uses of a proof](charge-sets.md)
- [Can an advancing proof supply the test of a changing index?](checked-index.md)
- [Where an endlessly advancing counter cannot get its work](closed-sources.md)
- [The same delay at every open solution](controller-answers.md)
- [Which paths can avoid cheap instructions?](counter-words.md)
- [Erasing the moving argument itself](erasing-the-shift.md)
- [Removing the argument at every requested label](essential-labels.md)
- [Where the first live child can wait](first-child.md)
- [Does stopping a single list leave infinitely many solutions?](free-delivery.md)
- [Does one fresh binder per level block early work?](fresh-scopes.md)
- [Updating the argument hidden in a list](list-actions.md)
- [Fixed choices with one repeated payload](one-slot.md)
- [A change at one supply in a recursive external test](one-supply.md)
- [A fixed point at its own parameter](own-row.md)
- [Recovering an input hidden in an endless computation](painted-inputs.md)
- [A long supply across repeated output layers](shifted-stack.md)
- [Do finite signed counts distinguish the two intended solutions?](signed-tests.md)
- [A change of operator on finding an equality](stopping-collision.md)
- [A change of fixed point when the merger search stops](stopping-test.md)
- [When two advances are charged to the same contraction](supply-windows.md)
- [A clock with one development per exponential](tower-clock.md)
- [A single input tests persistence under every substitution](uniform-calls.md)
- [A counter test that keeps the whole function](whole-input.md)
