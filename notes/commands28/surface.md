# The exact price of reaching a list inside one fixed class

28 December 2026 · [Question](surface-plan.md) · [Lean](Fee2.md) · [Review](../../reviews/commands28/surface.md) · [Replay](surface-replay.md)

One literal list entry can force a redex which admits a suitable substitution for every tag. It can actually expose the whole tagged call for **only finitely many tag classes**. This distinction holds for both [C021](../../research/claims/C021.md) and its Ω-coated form.

There is a strong limitation to using the resulting lower bound. Let h be **any** natural-valued function on closed β-classes with a supplied finite upper bound H and uniformly computably enumerable tests h(t) ≤ j. Choose either head. There are closed data giving an injective operator F with **one** fixed class and the following properties simultaneously for every t.

* Every literal endpoint is fixed. The least paid left cost for a comparison from X(F,t) to any endpoint is exactly h(t). Allowing every alternative representative of the **tag** cannot lower this cost.
* There are endpoints at arbitrarily late levels attaining that price which serve t. A comparison from the same source to **any** easy spelling costs strictly more than h(t).
* Whole-call exposure at some endpoint is equivalent to h(t)=0. Thus a single such list can recognize any computably enumerable saturated set of tags by actual exposure. No claim is made that the price of an arbitrary list has computably enumerable sublevels.

For example, zero can be assigned exactly to the β-class of one specified tag and H>0 to the rest. The absence of exposure is then not even searchable. Another singleton has no such exposure at any tag, by taking h identically positive. The result rules out a bound independent of F. A bound depending on F is a separate question.

## 1. Precise cost

Use [the boxed half W](absence.md#1-planting-a-closed-tag) and X(F,t)=W(F,t) W(F,t). Write F=C or F=λx.Ω (C x). The raw endpoints are exactly the two terms E bᵢ and E (d bᵢ) at level i of c, with b₀=b and bᵢ₊₁=S bᵢ. Write B for their literal set. No spelling can replace a raw endpoint without checking the direction of the transfer.

Fix t. As in [the single-tag proof](absence.md), a free parallel round can select only redexes whose two children cannot both specialize to W(F,t) modulo β under one closing substitution. A paid parallel round is unrestricted. Write Dᵢ(a,b) for a →* z ←* b with at most i paid rounds on the **left**. A round can be idle. An easy spelling y satisfies D₀(y,F y). An endpoint serves t if it is in the class of X(F,t) and lacks such an easy comparison. Use

    reach(i,y)  iff  ∃ u =β t, Dᵢ(X(F,u), y).

This permits changes to the tag, not arbitrary respellings of the starting fixed point. In fact the upper bound is attained at arbitrarily late rows for **each** u =β t separately. The result differs from the [ordinary price spectrum](discount.md), where both the metric and the minimization are different. In particular every X(F,t) in our example represents the unique fixed class.

## 2. A finite set of actual tags at one root

Say that y exposes t if y →* W(F,m) W(F,n) with m =β t =β n. This tests the entire term at the end of one finite path. There can be arbitrarily much work inside both halves.

For fixed F and y, only finitely many classes pass. Here is the full argument, including the divergent head case. Factor any exposure into a prefix of the deterministic weak-head path followed by work below that spine. At a given prefix the final argument reduces to W(F,n). Two hits after that prefix give convertible halves by confluence, hence convertible tags by [the half lemma](absence.md). Thus each prefix contributes at most one class.

If there is any exposure, continue it by the defining supply and decoder to F X(F,n). In the plain case continue to the outer abstraction. Factoring this reduction gives a finite weak-head prefix ending at an abstraction. From there no reduct is an application. In the coated case continue to Ω (C X(F,n)). Factor this reduction. Its weak-head prefix ends at an application l r whose operator reaches Ω. The operator cannot reach any abstraction by confluence and the unique reduct of Ω. Every reduct of l r is an application with left child a reduct of l. No such reduct has a W half as operator. In either case all successful prefixes precede this finite stop. See Surface.finitePath and finiteActual. This proves finiteness without a uniqueness assumption.

Exposure is **equivalent** to reach(0,y). For the reverse direction a free path starting at X(F,u) cannot release its root and can only move its two tags independently within their class. For the forward direction join m and n at w, reduce both halves to W(F,w) on the unrestricted right side and take u=w. This is Powers.zeroIff.

Whenever y exposes t, y serves t. Otherwise move a free comparison on y forward along the exposure on its left side. A free reduction from that exposed pair has to stop before the root. No reduct of F y can be such an unreleased pair. This uses precisely the two [head checks](absence.md#3-checking-the-two-heads).

## 3. What an inexpensive comparison forces

For either head, the proved projection gives the following rule, with sources and input data unchanged.

    reach(i,F y)  implies  ∃ j<i and z in {y} ∪ B with reach(j,z).      (1)

The first paid supply is forced before meeting F y. Decoding after it can use the actual right tag, which stays in the same class. The classifier projection then takes that one step of budget off the comparison. A free comparison on the right of a reach can also be appended with no increase.

Suppose reach(1,y) for some easy spelling. Append its free comparison and use (1). The resulting z has reach(0,z), so it exposes and serves t. It cannot be the easy y. It is an actual endpoint. Thus a finite prefix can witness only finitely many tag classes at zero, even when it serves every tag under the weaker open test.

For any k choose a single zero g whose entire image misses the finite set of exposures at levels below k. This uses the [finite avoidance proof](late.md#2-passing-from-individual-tests-to-the-full-finite-list) on finitely many tests of equality to a fixed tag. The map x ↦ g x reflects β-equality. For every g x admitting the cost-one comparison to an easy spelling, there must be a serving level at least k. The costly singleton constructions below explain why the comparison cannot simply be assumed.

## 4. The lower bound, including changes of spelling

Write F⁰ x = x and Fʲ⁺¹ x = F (Fʲ x). Fix an integer h ≥ 0 for this one tag. Suppose each raw endpoint y is easy or admits some D₀(y,Fʰ x). There is no bound on its own unfolding time, on x or on the right reductions. Then whenever reach(i,y) holds,

1. if y is a raw endpoint, i ≥ h,
2. if y is easy, i > h,
3. if y is literally Fᵏ x with k ≤ h, i ≥ k.

Prove the three assertions together by strong induction on i. For 2 append the easy comparison and use (1). A smaller comparison to y invokes 2 at the smaller price. A smaller comparison to an endpoint invokes 1. Either implies i > h. For 3 there is nothing to show at k=0. Otherwise (1) gives a smaller comparison either to Fᵏ⁻¹ x or to an endpoint, establishing 3 by the induction hypotheses. For 1 use the just proved 2 in the easy case. In the other case append D₀(y,Fʰ x) and apply 3 **at the current price**, already established without using 1 at that price. This order of proof prevents circularity even at price zero. See Powers.limit.

Conversely, one paid round at X(F,t) followed by free decoding gives F X(F,t). Repeating under F yields a path of cost at most h to Fʰ X(F,t). If a literal endpoint reduces to that term, it attains the lower bound. It must serve t by 2 and its equality to the fixed point. The proof does not use a converse to the classifier projection.

## 5. A single list for all the prescribed values

Let H bound h. For any proposed F construct a computable sequence of closed printed terms, as follows. The signatures used in Lean are Ticket, Tests, Plan and Program.

* One kind of address supplies a candidate x and a certificate that F x =β x. Check a pair of finite reduction scripts to a common literal target. On success print Fᴴ x.
* Another supplies u,j and evidence that h(u) ≤ j. On success print Fʲ X(F,u). One can accept j ≥ H directly. For a lower threshold run the corresponding enumerator for the indicated finite number of steps and check that it has listed the **literal** u. An enumerable relation on syntax has such finite positive certificates. No minimum has to be found by the printer.
* Every malformed record or failed check prints Fᴴ p(F), where p(F) is the ordinary self-application diagonal. The right print is p(F) at every level.

Enumerate all finite records with unbounded repetitions, for example by decoding the first coordinate in a pairing with an arbitrary padding number. Send unused codes to a fixed record. Thus every fixed x occurs under H powers. For each t the address with u=t and j=h(t) has a positive certificate and occurs at arbitrarily late levels. Lean uses the repository's comparison.verify for the first kind and a Boolean check with the exact positive-certificate equivalence for the second kind. Powers.trials proves Plan from these interfaces. Its proof does not assume that h is computable.

Use the original actual(J) data of [Price §3](price.md#3-generating-actual-syntax), without the special marker data of [Late §4](late.md#4-install-the-markers). Use either C or its coat built with actual(J). The ordinary construction of the numerical program K is as in [Late §5](late.md#5-build-the-closed-worker-without-presupposing-a-solution). Given the number n coding an arbitrary proposed source x, first form Jₓ = x sc(n), actual(Jₓ) and the chosen F as text. For a second input 2i form the left term above at i. For 2i+1 form p(F). Emit its literal normal code. The W half uses only syntax operations on the supplied data and the tag. None of the represented terms has to normalize. The checks are finite on every input. Apply this one worker's specification at x = K. The actual endpoints at all addresses then reduce to the prescribed terms with only double-binder operands in the selected steps. These deliveries are free simultaneously for every t. Powers.install checks the specialization and delivery.

The [compiler audit](../../reviews/commands28/surface-compiler.md) and [actual lambda reifier](../../experiments/commands28/reify.py) supply further details and controls. The construction of the numerical machine and program is ordinary. There is no claim of a formal compiler theorem. Powers.compiler starts from a cofinal ticket listing, the positive checks and the specified closed worker.

## 6. All fixed classes and all prices

Every printed term is fixed, by congruence since iterating F at a fixed point leaves its β-class unchanged. Thus every raw endpoint is fixed. For any fixed x find the row y printing Fᴴ x. Let z be its right partner. Then

    x =β F x =β F y =β F z =β F p(F) =β p(F).

The middle equivalence is [realization](../../research/claims/C021.md), with congruence under Ω if coated. This covers all closed solutions. All raw pairs now have equivalent sides, so C is injective on the entire closed quotient by C021. The coat is injective too, by cancellation at Ω.

Now fix just t. All ordinary certificate rows deliver at least h(t) nested powers. The right diagonal is easy by [the six-argument test](late.md#4-install-the-markers). A special row for u =β t delivers at least h(t) powers since h is constant on β-classes. For u not convertible to t, X(F,u) unfolds freely against this gate. If v is easy then F v is easy by performing its diagram inside the common F. Thus any number of extra powers preserves easiness. A free delivery to such a spelling makes the raw term easy. These alternatives exactly imply the hypothesis of §4 with h=h(t). Choose any u =β t. Use the same one-paid path at X(F,u) with the gate still fixed at t. Every decoder step is free under any of these gates. The special row for u at h(u)=h(t) attains the bound at arbitrarily late levels. See eachSpelling in the [cofinal control](../../results/commands28/surface/Cofinal.txt). No step requires enumerating inequivalence or recognizing the free gate.

## 7. A separation between two tests

Given a fixed closed r take h(t)=0 when t =β r and h(t)=H otherwise, for any H>0. For j<H test the equality certificate to r. For j≥H accept. The surface equivalence of §2 then identifies exposure with that precise equality. Its complement is not searchable by [the omission argument](absence.md). See Powers.fees and noNegative. More generally, replacing equality to r with any saturated computably enumerable predicate proves the assertion in the introduction.

If h is identically 1 or larger, **no** raw spelling exposes any tag, yet every tag has arbitrarily late service within the same singleton. Thus absence of a whole closed exposure alone gives no infinitude theorem. The construction uses a supplied finite H. Removing this restriction for a single list, and forcing infinitely many serving rows in all finite examples, are separate open steps. None of these comparisons determines whether a finite count greater than one is possible.
