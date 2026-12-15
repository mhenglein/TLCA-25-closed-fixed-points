# When the same operator is used twice

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7752828679) · [Square](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7752875346) · [Applications](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753101177) · [Reversal](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753014198) · [Two quotients](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753048799) · [Checks](../reviews/shared-operator.md)

For a closed λ-term F write S(F) for **all** closed solutions of F x = x modulo β alone. A reversal R satisfies R x = F (R (F x)). It takes S(F) to itself. The shared program of [Stream labels §4](stream-labels.md#4-when-the-same-binder-supplies-both-operators) uses one binder h for both roles of F.

**At finite fixed count the square of this program on S(F) is constant.** Hence if there are two classes its action cannot distinguish them. This answers the [question there](stream-labels.md) for that program. It leaves the [original problem](../research/problem.md) open. We give a test on general fixedness proofs and show why mere reversal on codes cannot give this argument, even under complete finite counts at every power.

## 1. One shared binder

Use I = λv.v. Put

    D = λd h y.h (d d h (h y)),         V(F,x) = D D F x.

Thus V(F,x) = F (V(F,F x)) even with x free. For any closed parameter t take

    A_t = λd h y.(t h) (d d h (h y)),
    B_t = λd h y.h (d d h (t h y)).

Start at any X in S(F). Set

    x_t = A_t A_t F X,                  z_t = B_t B_t F x_t.

Three head steps and F X = X give x_t = (t F) x_t. The same calculation with the roles exchanged gives z_t = F z_t. All t qualify, including terms without a binder reduct. At t = I the two displayed programs reduce **under their binders** to D. Thus z_I = V(F,V(F,X)). At t = λh y.I the first answer is I for every X, giving one common z_t.

By the [waiting argument](marked-answers.md#2-what-a-classifier-can-see) any partial computable β-invariant integer classifier total on S(F) has one value on this entire double image. Indeed on each family compose with t ↦ z_t, yielding a total β-invariant on closed terms, hence a constant. All families pass through the same answer. If the double image has two classes this gives a pair inseparable by any such promised classifier and infinitely many fixed classes. A finite exhaustive list would give exact labels by positive search against distinct representatives.

At finite count write c for the common value. Then V(F,c) = c, by evaluating the third iterate both ways. Every periodic point of V(F,−) **within S(F)** is c. On a two-element set a nonconstant transformation is a permutation, so V(F,−) itself is constant there. This conclusion does not require both solutions to come from fixed point combinators. To check sharpness of the hypothesis, at Ω = (λx.x x)(λx.x x) the shared program is [injective](stream-labels.md#4-when-the-same-binder-supplies-both-operators). Here S(Ω) is infinite and the families need not be constant.

## 2. The two requirements on a proof

Call a fixed class X **liftable** if there is a closed program A with

    A t ∈ S(t F) for every closed t,        A I = X.

Write L for the set of these classes. It includes all values Y F of programs choosing a solution at every operator, by taking A t = Y (t F). It is preserved by any uniform program J g that maps tuples in S(g) to S(g), by applying J at t F to the given lifts. A lift may use F and fixed parameters.

For a closed operation P on fixed tuples ask for either or both of these witnesses.

* Outer. A program A(t,x) gives a member of S(t F) for every closed t and tuple x in S(F), with A(I,x) = P(x).
* Inner. A program B(t,x) gives a member of S(F) for every closed t and tuple x in S(t F), with B(I,x) = P(x) on S(F).

The outer condition puts the whole fixed-input image in L. The inner condition makes any classifier of §1 constant on the outputs on tuples in L. Insert a lift in each slot with the same t and use the common answer at λh y.I, where S(t F) has just the class of I. These conclusions also hold with computable maps on names respecting β in the inner condition and a computable version of L throughout, since waiting only needs a computable invariant.

Thus under finite count any two stages with these witnesses give a constant, allowing **different** computations at each slot and arbitrary uniform preserving operations between stages. In a simultaneous system on S(F) with both witnesses for every right side there is exactly one solution. All outputs belong to L, so applying the system to any tuple in L gives its constant value there, itself in L. This counts solutions subject to the original fixedness promise. It gives no bound on other solutions of the auxiliary system. For unary P with both witnesses, at m finite classes and l in L the image size is at most min(l, 1+m−l). For m > 1 there is a common pair on which **every** such P agrees, by choosing within L when l > 1 and arbitrarily otherwise. Compare [the independent-operator test](stream-labels.md#2-a-common-pair-for-all-the-calculations), which need not permit the shared binder.

### A finite test on the actual contractions

Take a [symmetric certificate](symmetric-proofs.md#2-the-two-paths-and-the-last-block) for p(f,x₁,…,xₙ). Thus there are two β-reductions

    p →* R,                    p →* f Q.

R,Q are the same skeleton with certain leaf slots filled by fʳ xᵢ and fˢ xᵢ respectively, allowing exponent zero. Use disjoint slots. The f and xᵢ are rigid free variables. Filling with F and any tuple in S(F) gives a fixed answer. In the following two tests mark a subset of application nodes of p. Track copies of each mark in each reduction. No marked application may itself fire on either path. In the common skeleton the markings must agree outside the slots. Require additionally

1. for the outer test, the additional application in f Q is marked and no slot has a mark inside it,
2. for the inner test, that application is unmarked and **all** applications inside the displayed blocks at the slots are marked.

Use separate subsets for the two tests. In the second test one may restrict the slots to actual disagreements, leaving the equal parts in the common skeleton. These are finite sufficient tests, with no completeness claim.

Indeed translate a marked application U W to (t U′) W′, recursively translating both children and using fresh t. This commutes with substitution, and the prohibition on firing ensures both paths replay. At I one recovers p by β. In the outer test the aligned filled results agree when F xᵢ = xᵢ and the extra application acts by t F. In the inner test the blocks agree when (t F) xᵢ = xᵢ and the extra application acts by F. The witnesses therefore have exactly the two required laws. For D D f x use R = p and the three head steps for f Q with the slot changing from x to f x. Mark the outer h application in both copies of D for the first test and the inner h application for the second. The single argument f is shared throughout.

**Even just the outer test excludes a finite exit** p =β fᵏ xᵢ. Specialize f and all xᵢ to I, leaving t free in the translated term W. The proof gives W = (t I) W openly. Therefore weak head reduction reaches t J W′ with J =β I and W′ =β W by confluence, factorization and cancellation at the rigid head. The next tail has the same property. For fresh v, J v reaches v by weak head reduction since it is convertible to that variable. Thus at t = I each segment replays through its first t and substitution into this calculation reaches the literal next tail. Hence weak head reduction diverges. A finite exit would have given I at this very specialization, impossible. The inability to mark a certificate need not witness an exit. Copying a site that fires on one branch can obstruct this test.

## 3. Does the reversal equation alone obstruct a permutation?

On names it does not. Here a computable map on closed β-classes means a computable operation on syntax respecting conversion. A reversal at a power k must halt and respect conversion on Fix(Fᵏ) and satisfy R x = F (R (F x)) there. Iterating makes its output return at k too. We ask it to distinguish at least two fixed anchors. Use actual periods of maps on the quotient, with no imposed law at a free argument.

For every n ≥ 2 there are two computable proper injections F₊,F₋ on closed β-classes with the same **computable** counts

    |Fix(Fᵏ)| = n + (2n+3) ∑ {p | p prime, p ≥ 7 and p divides k}.           (2)

Here the sum is of the primes. At F₊ each permutation of the n fixed anchors extends to a computable injective reversal on all names. At F₋ every computable reversal on all names is constant on those anchors. Even selecting an index for some successful ordinary program separately at each k has exactly the strength of computing a **binary diagonally noncomputable function**. This contrast is purely computational. In particular neither F is asserted to be a closed term acting by application.

### The periodic actions

Use a standard enumeration φₑ of partial computable functions. Assign the primes p ≥ 7 in order to e = 0,1,… . Start with n distinct anchors and at each p take 2n+3 cycles of length p with raw names (label, i) at phases i modulo p. The action advances i. This is the entire positive example's periodic part. Arbitrary permutations of the anchors and reflections i ↦ −i on all cycles give reversals.

For the negative example the old names above are always valid. If φₑ(e) outputs a bit b, impose quotient b on **that prime's block together with the anchors** and introduce 2n+2 fresh independent p-cycles. Give fresh names with a finite certificate of this event. If no such event occurs, make no change. This is a computably enumerable (c.e.) space with c.e. equality. Invalid codes may simply denote the first anchor, since a finite certificate is checkable. The quotient at an event leaves one old p-cycle, so the new cycles restore the same counts (2).

Here are the two maps defining the quotients. Each maps into the anchors and one cycle Cᵢ, using the indicated coordinate of this table. Anchors map to themselves on both sides. In each quotient identify exactly names with equal images there.

| Raw name | Quotient 0 | Quotient 1 |
|---|---|---|
| First group, anchor label a and phase i | Cᵢ | a |
| Second group, anchor label a and phase i | a | Cᵢ |
| Last group, label d in {0,1,3} and phase i | Cᵢ | Cᵢ₊d |

The maps commute with advancement, so the quotient actions are permutations. Other primes share just the anchors. An old name for a different prime can be periodic at p only if it represents an anchor.

### Incompatible choices at a single prime

No assignment of old output names to all the old inputs of this block and the anchors can meet all three requirements below.

* It takes anchors to anchors, distinguishing at least two.
* It respects both quotients.
* In both it is a reversal.

Indeed the two resulting maps must preserve the set of pairs occurring in the table, including the diagonal anchor pairs. On the cycle each map is either a constant anchor or a reflection i ↦ r−i. If the first map is constant at an anchor, all the pairs (Cᵢ,a) would force all anchor outputs on the other side to equal that same anchor. Use the other group for the converse. So both are reflections. For reflection phases r,s the three offsets would have to be preserved by d ↦ s−r−d. The image of zero makes s−r one of 0,1,3. With 0 the image of 1 fails, with 1 the image of 3 fails, with 3 the image of 1 fails. Here p ≥ 7.

Suppose an oracle gives an index of a successful reversal on each k promise, with no demanded agreement across different k. To compute a binary d(e) different from φₑ(e) whenever defined, run the following race at the assigned p.

1. On the bit event, return its opposite.
2. Run the proposed program on **all old inputs of this block and the anchors**. Seek proofs matching each output to an old name there, using an anchor name on each anchor. Once complete, find a quotient bit at which this finite table fails by the preceding argument. Return that bit.

Without a bit event the second procedure succeeds by (2) and the old cycle description. If a bit event subsequently picked the failing quotient, the recorded equalities would still be true and the actual map would fail, impossible. The proof also works if output names on the periodic promise are computed with the oracle directly. A computable d would fail at an index for itself.

Conversely given binary d as above, 1−d(e) predicts the quotient whenever it is imposed. On an old cycle whose predicted image uses phase i+l, use the reflection i ↦ −i−2l on the raw names of that same cycle. Its projected phase is −(i+l). When the predicted image is an anchor, use i ↦ −i. Fix every anchor and reflect each fresh cycle at zero. This respects both the predicted quotient and the unmodified block. To give an ordinary index at k, hardwire just the predictions at primes dividing k. Search for a matching name among the anchors, the relevant old blocks and the fresh cycles as their certificates become available. These suffice on the promise. No test for nonoccurrence is required. Binary d exists, for instance with the halting oracle.

### Realizing the periodic actions on all names

For clarity, both actions can be put on precomplete c.e. spaces without extra periodic points. In [the column construction](../research/approaches/A006.md) take the prescribed periodic space P as base and add (i,j) for natural i,j. F advances height j on these columns and acts on P by its permutation. Run program i on i with output coding a name. For a P-name u send each (i,j) to Fʲ u by an identification. For a column name (l,h) identify (i,j) with (l,j+h). Also identify all heights of every directed column circuit of positive total shift with one designated anchor. Take equivalence closure. These are c.e. rules. A program ignoring its input and waiting on any partial computation gives a totalizing name at height zero, so the space is precomplete.

Before circuit collapse, paths in a component meet in the forward direction, treating P-classes as sinks. This follows for a single edge and is transitive for a partial function. Thus each component ending in P has one value there. A positive circuit has no path to P, so its collapse causes no new equality in P. Every column leading to it collapses too. Other components without a P value cannot identify different heights of a column. Two paths starting in that column and ending in the same column at different times could only add a circuit of weight zero, preserving the height difference. This proves there are no extra periods. Equality after a shift cancels, by subtracting one from both heights at a meeting, or by cancellation in P when a P value exists. Positive circuit components already have assigned anchor values. An unused column whose program diverges has a missed bottom, since heights cannot decrease on a path to that sink. This gives proper injectivity. The [precomplete numbering isomorphism](../sources/README.md#computable-maps-of-β-classes) transports both actions to closed syntax. Periodic names can be recovered on the promise by positive search, including for the race above.

Finally **any** computable reversal on the periodic part of a proper injection on such a space extends computably to the whole space, retaining injectivity if given there. In the [direct limit](complete-orbits.md#application-to-the-direct-limit) use integer translates [x,i] with [F x,i] = [x,i+1]. Let S advance the translate index. The periodic part is already represented at index zero. There a reversal R satisfies R(S⁻¹ x) = F(R x). Apply the [extension lemma](complete-orbits.md#1-extending-an-action-on-names) using the **inverse** shift as source and F as target, prescribing R on all periodic classes. Restriction of the extension to index zero then has F R F = R. This proves the positive global assertion. The oracle sufficiency above only concerns the promised inputs and the choice of ordinary programs at each power.

## 4. What remains

At a genuine finite fixed set, lifting both roles of an application excludes a nonconstant permutation without any assumption on the other periods. The computable examples show that the spectrum and the bare orbit equation alone give no such argument. Can every infinite [symmetric proof](symmetric-proofs.md) be given the two lifts after changing its presentation? Even this would still require an argument involving the **entire** fixed set to decide Q001. In particular we have no exclusion of an arbitrary closed R acting by a permutation there solely from the open law F R F = R.
