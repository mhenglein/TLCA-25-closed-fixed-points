# How large can a finite fixed set be?

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7865567115) · [Size bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7865623691) · [Common sets](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7865725262) · [Checks](../reviews/finite-index.md)

Write N(F) for the number of **all** closed fixed classes of a closed untyped λ-term F in pure β. This includes terms without a head normal form. Use finite syntax, with one node for a variable, an application or a binder. Let

    M(s) = max({1} ∪ {N(F) | size(F) ≤ s and N(F) is finite}).

There are only finitely many closed terms of a given size up to renaming. The following alternative is exact.

* If one is the only finite count, M is identically one.
* If **any** finite count above one occurs, M eventually exceeds **every** total computable function. Even an arbitrary total upper bound on the finite counts, given the whole syntax of the operator, computes the halting problem.

Both conclusions still hold if we consider only the [A043](../research/approaches/A043.md) normal operators of order three, with one unused binder, one doubled binder and a single occurrence of the input. Only the operator has a type restriction. In particular, a computable upper bound of any growth rate on this fragment would resolve the [original question](../research/problem.md) in the negative.

A different route to a positive answer would reduce finiteness of computably enumerable sets to finiteness of N. The proposed reduction would itself yield another reduction on which **all** infinite examples evade several tests for infinitude at once. For any effective exhaustive table and any number q one could find two indices of the **same finite set** with q positions all equal under one index and all different under the other.

We have neither the upper bound nor such a reduction. **TLCA 25 is open.**

## 1. Products and waiting

Suppose N(B) = n is finite and n ≥ 2. For each r ≥ 1 there is an effective operator with exactly nʳ fixed classes. Start with B. To add one factor to D, use

    λp.⟨B(p K), D(p K′)⟩

with Church pairs and the two selectors K,K′. Every fixed input is equal to the displayed pair and its projections must be fixed by the two factors. Conversely every pair of solutions is fixed. Both projections respect equality. This proves the product formula including the upper bound with no assumption on the syntax of a fixed input.

For each machine e compute an operator Tₑ which becomes the product with t+1 factors if e halts after t steps. Use a [totalizer for closed terms](../sources/README.md#computable-maps-of-β-classes) on the program returning the indicated finite syntax. Apply the count-preserving A043 compiler to Tₑ, obtaining Gₑ. Let b be any total function of the compiled syntax which bounds its count whenever finite. On a halting run,

    t < n^(t+1) = N(Gₑ) ≤ b(Gₑ).

Thus a single query to b suffices to decide halting by bounded simulation. The query is computable before knowing whether e halts. Nothing is required of Tₑ on divergence. We can also query a bound indexed only by size.

**Size.** Fix a binary machine taking a string w to a natural r when it halts. There is a constant c depending only on the machine and B such that its halting computations satisfy

    M(c |w| + c) ≥ n^(r+1).                                             (1)

Indeed a fixed λ-program reads a list of bits, runs the machine, and on success constructs the operator with r+1 factors by numeral iteration of the pairing formula. This uses ordinary representation of partial recursive functions on numerals. Compile the fixed part to S,K once. Append the input as an application tree built from fixed S,K blocks for the empty list and the two cons operations. Thus the number of leaves is linear in |w|+1. In A043 §1 each leaf is replaced by bounded syntax, §2 uses linearly many blocks and one occurrence per supplied variable, and §3 adds a fixed wrapper. The final translation in §4 adds a bounded amount per constructor including its parameter and identity. Node count ignores the lengths of variable names. This proves (1) for the restricted envelope as well.

Given total computable g, take w to code s in binary and run g(s). Eventually c |w| + c ≤ s, giving M(s) > g(s). More generally let g(s) be the limit of a computable approximation with a(s) actual changes, where log₂(a(s)+2) = o(s). Use one machine reading a self-delimited pair s,a(s). It outputs the approximation after that many changes, taking stage zero if there are none. The pair needs o(s) bits. It need not be computable from s, since (1) is a maximum over **all** programs of bounded size. This proves the same eventual domination for such g.

## 2. Tests on programs

Let Wₑ be the e-th computably enumerable (c.e.) set of naturals. Write FIN for {e | Wₑ is finite} and A for {F | N(F) is finite}, on an effective numbering of closed syntax. Use ≤ₘ for computable many-one reduction and ≤ₜ for computation with an oracle. Write 0′ for the halting problem and 0″, 0‴ for its next two jumps. We use the [arithmetical hierarchy and completeness of FIN](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=68) (Marks, Theorem 16.7 and Proposition 17.5). In particular Σ₂ means c.e. relative to 0′, and FIN is Σ₂-complete.

The test N(F) > k is uniformly Σ₂. Guess k+1 terms with finite proofs of fixedness and require that no finite β-proof equate any two of them. Thus A is Σ₃ by existentially choosing k for the complementary test. The [stopping printers](stopping-printers.md#5-how-much-can-a-positive-schedule-express) have N = 1 on a prescribed Π₂ predicate of numbers and N = ∞ elsewhere. So A is Π₂-hard. In particular

    A ≡ₜ M ⊕ 0″,                                                        (2)

where ⊕ gives access to both oracles. From the right one queries N(F) ≤ M(size(F)) using 0″. From the left one has 0″ by hardness, can discard all infinite inputs through the requested size and can find each remaining count by threshold tests. For the restricted envelope one first compiles the input of the threshold test on the right. Take the fragment defined by the stated syntax restrictions and admitting a simple typing of order at most three. It is decidable by syntax and simple type inference, instantiating remaining type variables by ground types.

Consider the following two sufficient conditions for a finite example above one, with computable families of closed operators.

    (R)  Wₑ is finite  iff  N(Fₑ) is finite.
    (L)  Whenever Wₑ is finite, |Wₑ| ≤ N(Gₑ) < ∞.

**(R) implies (L).** Here and below we use [Kleene's recursion theorem](../sources/README.md#simultaneous-labels-and-retraction) with parameters. For any Σ₂ predicate C(e,d) take a computable h with

    h(e) ∈ FIN  iff  C(e,h(e)).

Indeed reduce C to FIN on the pair and let the program with index h(e) enumerate the set given by this reduction at (e,h(e)). For (L) take

    C(e,d)  iff  ∃k ( |Wₑ| = k and N(F_d) ≥ k ).

The cardinality test at fixed k is decidable in 0′. If Wₑ is finite but h(e) is outside FIN, then N(F_h(e)) is infinite by (R), making C true, impossible. Thus Gₑ = F_h(e) works. If Wₑ is infinite, C fails and this particular Gₑ still has infinite count.

**Under (L) every total bound b computes 0″.** By §1 it computes 0′. Ask whether Wₑ ever acquires more than b(Gₑ) elements, using 0′. By (L) the answer is yes exactly on infinite Wₑ. No information on N(Gₑ) for those e is needed. For a bound restricted to A043 first compile Gₑ. So in this case the bound already supplies the jump on the right of (2). More generally for any such b, A ≤ₜ b ⊕ 0″ by testing the threshold b(F). If A is Σ₃-complete this forces every b to compute 0‴.

**Under (L) the envelope eventually exceeds every total 0′-computable function g.** Simulate its computation using the finite stage approximations to 0′, for at most the stage number of steps. Whenever there is an answer r, enumerate the first r+1 numbers. The true computation uses finitely many queries, so the answers stabilize and the resulting c.e. set is finite of size greater than g(s) on input s. Compile its index to Gₑ. The whole computable syntax generation on s can be run by a fixed program from a binary input for s, with a closed evaluator returning the specified term up to β. The size argument of (1) again applies.

## 3. What a reduction must avoid

Here is a simultaneous restriction. Suppose (R) holds. Let P(d) be **any** Σ₂ sufficient test of N(F_d) = ∞. Choose any total 0′-computable b(e,d,k). There is a computable h such that for **every** e, writing d = h(e),

    Wₑ finite  iff  W_d finite  iff  N(F_d) finite,
    P(d) fails,
    |Wₑ| = k < ∞  implies  N(F_d) > b(e,d,k).                          (3)

In the construction of §2 take

    C(e,d)  iff  P(d) or ∃k ( |Wₑ| = k and N(F_d) > b(e,d,k) ).

This is Σ₂. If P held, d would be in FIN, contradicting its infinite count. An infinite Wₑ now forces d outside FIN. A finite Wₑ cannot give d outside FIN since an infinite count passes the threshold. This proves (3). The program generating h uses the description of the predicate. It needs no oracle.

Each of the following tests can be included **together** in P.

1. Two fixed points differ on some [finite head view](../research/claims/C004.md). A proof of one view is finite. Absence of that view on the other input is a universal check on finite reductions.
2. Some expression X(z) satisfies F_d X(z) = X(z) with the variable free, and has two inequivalent closed instances. Guess the proof and the instances. Inequivalence is the absence of a finite β-proof. The same test works for any c.e. sound proof system certifying fixedness at all closed inputs.
3. Some primitive recursive sequence gives closed solutions **with fixedness proofs** at every index, with no equality proof between any two different positions. After guessing a program in this total language both requirements are universal.

For test 2, if there were finitely many images on closed inputs, pick representatives and compute the class of X(t) by searching for equality. This label is constant on β-classes of t. Every such total computable labelling of closed inputs is constant. Otherwise use a waiting term whose program finds the label at its own syntax and returns an input with another label. The [self-reference and totalization](../research/approaches/A019.md#a-general-waiting-argument) force equality of the labels. This proves sufficiency even for a total computable map on closed syntax respecting β.

On unrestricted operator syntax, test 2 with open β-proofs alone is **Σ₂-complete**. In [Stopping printers §§1,3](stopping-printers.md#3-a-prescribed-set-of-parameters-with-one-solution), the missed numerical test gives the identity-phase delayed program X(t), fixed by a β-join with t free and injective on closed tags. When all tests hold there is only one class. Apply that construction to the complement of any Σ₂ set as in its §5. Thus (3) requires infinite examples outside even this complete test. A pointwise assertion on all closed arguments by itself supplies no open proof. The absence of an open proof for a single family would also leave other families to test.

**One level higher.** If A is Σ₃-hard, replace FIN by the Σ₃-complete index set E of cofinite c.e. sets (§5) and the proposed family by a reduction from E. For any Σ₃ sufficient test P and total 0″-computable b(e,d), one obtains

    e ∈ E  iff  d ∈ E  iff  N(F_d) finite,
    P(d) fails,                    N(F_d) > b(e,d).

Indeed use C(e,d) given by P(d) or (e ∈ E and N(F_d) > b(e,d)). Obtain the self-reference by reducing to E and using the same program construction, since E is invariant under equality of the enumerated sets.

Now P can also include the existence of a computable sequence of pairwise inequivalent solutions. After choosing the index, totality with correctness is Π₂ by requiring a terminating computation and finite fixedness proof on each input. A collision is c.e. This also allows as a separate test **any** nonconstant total computable β-respecting map on closed inputs taking values in the fixed set. Respect for β is Π₂, by asking for an equality proof for each proved input equality. The two different outputs have a Σ₂ test as before. Thus the infinite rows admit neither kind of witness, even with no prescribed growth rate for finding the proofs.

## 4. Two enumerations of one finite set

Assume (R). Take **any** total computable table t(d,i) of closed fixed points of F_d covering every class at least on finite W_d. Such a table always exists. Use i as a proposed term with a proof of fixedness, falling back to self-application on an invalid certificate.

For every finite prefix set B and every q ≥ 1 there are indices a,d for **the same finite set containing B** and q+1 positions such that

* all those entries agree at a,
* they are pairwise inequivalent at d.

Thus even on finite sets the pattern of equalities between fixed names must depend on the enumeration index. This remains true if the names themselves may depend arbitrarily and computably on that index.

**Proof.** Choose r with Wᵣ = B and let m = N(Fᵣ). Among Wₑ finite containing B the counts are unbounded. Indeed restrict the reduction to programs enumerating B ∪ Wᵢ. A common upper bound on the finite rows would make FIN a Π₂ predicate by testing just that threshold.

Choose such an e with more than mq² classes and a finite list I of mq²+1 positions with pairwise inequivalent values there. Neither choice need be computable. Use self-reference to enumerate a set of index j. First output B. Search for proofs that t(j,i) for i in I take at most mq values. This is a positive search, by trying partitions and finite proofs within blocks. On success output the whole of Wₑ.

* If the search never succeeds then Wⱼ = Wᵣ. There are more than mq classes at j on I. Take one position from each. Some class at r contains at least q+1 of them.
* If it succeeds then Wⱼ = Wₑ. Some class at j contains at least q+1 of the positions of I, separated at e.

Only finite programs and finite evidence are used in the search. In particular no search for a negative answer to a β-question is needed.

**If even the count is independent of the index.** Suppose that on finite sets N(Fₑ) depends only on Wₑ. Write m for the count at the empty set. For any chosen finite W and any total computable p there is an index d for W such that the first p(d) table entries give at most m classes. Start empty and wait for those entries to have at most m values before printing W. Failure of the search would itself guarantee success. W can have arbitrarily large prescribed lower bounds on its count by the preceding argument. With the proof table this hides the extra points beyond any one computable cutoff on **certificates**. It says nothing about the size of a point without a proof.

## 5. An exact control with two equations

Here the stronger completeness phenomenon is real. One fixed injection f and one effectively varying injection Hₑ can have **exactly**

    1 + |ℕ ∖ Wₑ|                                                         (4)

common closed fixed classes. Each injection alone has infinitely many. We can ensure all common solutions show the same finite head views. There is no nonconstant total computable map on closed terms respecting β with its values among those common solutions.

**Labels.** Take any closed term J realizing on closed inputs the single exceptional block consisting of the numeral zero and the numerals i+1 for i ∈ Wₑ, up to β. This is uniform by the [one-block construction](joint-images.md#2-one-exceptional-equivalence-class), using a fixed default zero. Write vᵢ = J applied to numeral i. Thus v₀ and the surviving vᵢ₊₁ for i outside Wₑ are different classes. Each surviving class is separated from the rest of this list by two c.e. predicates, equality to that entry and equality to some entry at a different index. We need no algorithm deciding which indices survive.

To give the labels identical head observations take Ω = (λx.x x)(λx.x x), I = λx.x and

    D = λu t.Ω(u u (I t)),                     R(t) = D D t.

Then R(t) is fixed by Ω. The [equal-time cancellation theorem](closed-choices.md#carrying-an-argument-around-the-recursion) applied with g = I makes R injective on closed classes. No R(t) reduces to an abstraction, by confluence with Ω applied to its recursive argument. In particular the listed labels R(vᵢ) are a family of **actual** divergent fixed points with count (4) on the list. Ω itself admits all R(t).

**Exhaustion for a pair.** Apply [A105 §§1–3](joint-images.md#1-a-fixed-first-equation-and-a-variable-second-equation) to the c.e. β-saturation of the list R(vᵢ). Its construction takes a fixed first injection and an effective second one. Their common solutions and even their common image are precisely the pairs ⟨R(vᵢ),k⟩ for one fixed k. Injectivity of R and pair cancellation prove (4). Under the pair binder the first operand has no head to display, and the second is constant. The separating predicates for a surviving class still work on the pairs. Any nonconstant computable β-respecting map into them would therefore induce a nonconstant total computable bit on all closed terms by parallel search, contradicting §3.

For (R) one can let the omitted numbers instead be the stages at which a new element enters a given enumeration, with at most one fresh element per stage. This yields one plus its cardinality. For a control satisfying (L) but failing (R), reserve a block of i different numbers at the stage of the i-th new element and cancel it at the next such stage. Formally omit codes (s,j) where stage s receives the i-th new element, 1 ≤ j ≤ i and there is no later event. The complement is c.e. A finite enumeration thus gives one plus its size and an infinite one gives just one.

**Complexity.** Cofiniteness is Σ₃-complete. For clarity, write a Σ₃ test as ∃i ∀j ∃t Q(e,i,j,t) with Q decidable. At stage s for each i ≤ s record the largest length ≤ s of an initial segment of j's having witnesses ≤ s. Introduce one fresh marker at position s. Whenever the record at i increases, enumerate the numbers currently marking positions j ≥ i and replace them by fresh markers. Use successive unused natural numbers throughout. If some i has unbounded record, every marker at or above i is eventually printed. Otherwise each position moves only finitely often, leaving infinitely many distinct omissions. All numbers are used sooner or later. The converse upper bound is immediate by guessing a cutoff beyond which every number is printed.

Thus finiteness of a common fixed set is Σ₃-complete already in this family, since the threshold tests of §2 still apply using two proofs per point. In particular the final restriction of §3 gives infinite common sets with **no computable sequence** of pairwise inequivalent members. One can also obtain Σ₃-completeness by counting only the [openly certified specializations](protected-evaluations.md) of a single equation, using its formula (2) and the same threshold test on certificates. In that construction every unrestricted count is infinite.

In fact there is a computable infinite sequence of pairwise inequivalent common solutions **exactly when** ℕ ∖ Wₑ has an infinite c.e. subset. In one direction enumerate distinct surviving indices in that subset. Conversely search the list for each term in a proposed sequence, using equality proofs. At most one position has the default value. Deleting that single position if present, with no uniformity claim, leaves infinitely many different surviving indices.

## 6. Even an observer cannot decode this list

We can choose the implementation in §5 so that if a closed observer T on a fixed set S(F) hits **two distinct** common solutions on S(F), then N(F) is infinite. This forbids a finite single-equation presentation with decoding, even if the new names have a very different shape. It leaves a transfer of the **count alone** open.

First, suppose a closed H makes two different observations on S(F). Suppose one output has a representative W and there is a bound b such that every reduct of W continues to a term in which every **closed β-redex subterm** has size at most b. Closed here means closed as a term on its own, including when found under a binder. Then N(F) is infinite. Use [Contexts.alongSequence](../formal/FrontierResearch/Contexts.lean#L91) with indices b+i. Each forbidden seed is a closed redex [larger than its index](../formal/FrontierResearch/Recurrence.lean#L360), hence absent in such a continuation. The [stdin check](../reviews/finite-index.md) derives this criterion directly. It allows arbitrarily large redexes with free occurrences and requires no bound on the size of W's reducts.

Take J from the [normal generators](finite-without-return.md#2-normal-generators), printing only pairs of closed numerals in the exceptional block, with every member linked to zero. Each reduct of vᵢ continues to a finite finished forest under its binder with all payloads normalized to numerals, by [cofinality](finite-without-return.md#cofinal-finite-forests). Its generators and indices are normal. Outside the payloads every actual redex contains the letter bound at the outside, free in the redex itself. Hence no closed redex remains there.

For R(vᵢ) use the equivalent representative D₀ D₀ vᵢ with D₀ = λu t.Ω(u u t). Every reduct continues to a term

    Ωᵐ(D₀ D₀ V),

where the prefix means m applications of Ω and V is such a finished numeral forest with its outer binder. Indeed advancing the displayed D₀ D₀ and supplying its last argument gives one more Ω. This two-step advance, also developing the payload, extends a full parallel development since D₀ has only the stationary redex Ω internally. The same cofinality argument as for forests applies. Finish the last payload afterwards. The only closed redexes there are Ω and D₀ D₀. Their sizes are bounded independently of m and V.

Finally, if T hits two different common solutions, let H take the first projection of its result. These two first fields differ since the common second field k is fixed. The preceding criterion applies to either of them. No bound on redexes inside k is claimed.

**Next question.** Can the finite side of (L) be secured for a single equation even with no demand on the infinite side? A last block in a computable list can survive because no later event occurs. The two-equation argument enforces membership in the list. Dropping either equation loses this upper bound even at the empty set.
