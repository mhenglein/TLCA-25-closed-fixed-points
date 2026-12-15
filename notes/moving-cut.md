# Moving the cut in a fixed-point calculation

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7738925403) · [Pointwise](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7739078568) · [Rotation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7739129990) · [Programs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7739220559) · [Omissions](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7739378510) · [Checks](../reviews/moving-cut.md)

Use finite β-conversion, including on divergent terms. A **choice** Y is any closed term with Y f = f(Y f) for every closed f. Write S(f) for the closed fixed classes of f. All functions are closed λ-terms unless specified, and ∘ means ordinary composition with its argument abstracted. An open equation in a variable means conversion with that variable free.

Suppose A(B x) = F x on all closed x. Moving the cut gives g = B ∘ A. Then A and B give inverse bijections between S(g) and S(F). Indeed, they preserve the equations by composition, and each composite on the appropriate fixed set acts as identity. This covers **all** fixed points. Can varying the cut and the choice produce enough different answers to contradict finite exhaustion?

## 1. The difference between chosen and actual classes

There is a closed injection C on closed β-classes, with **one** answer Y C over all choices Y, and a single open factorization C = A ∘ B for which the chosen answers Y (B ∘ A) include a closed injection of all closed β-classes. The transfer by A still gives an injection. Yet even after this move, **all choices together miss another closed injection of fixed classes**. In particular the two full counts are both infinite.

The two families can have exactly the same rate of unfolding, any sufficiently large integer p. They have different recursive syntax. The exclusion works even with open programs exposing arbitrarily many unary heads of their argument, with no upper bound on how many steps they need. It applies to every cut with the outside factor of the form in §4. On the other hand no finite list of choices covers S(C) even with **arbitrary** pointwise cuts, varying with the target. Sections 5–6 give the lower bound which proves this.

A classifier means a partial computable integer function on syntax, total and β-invariant on the fixed inputs of the stated operator. On each displayed injection separately such a classifier is constant, by composing with the injection and using [precompleteness](marked-answers.md#2-what-a-classifier-can-see). The same holds on both sides of the bijection. A finite exhaustive list would give a separating classifier by search. These are ordinary proofs, and the example has no finite bound on its full count. [TLCA 25](../research/problem.md) remains open.

## 2. The two families used in the proof

Use the first construction of [Binary spellings §§1–4](binary-spellings.md#3-one-list-for-every-short-return), say with threshold 2. We recall the facts used here. In the literal syntax, with fresh observation name a, write

    L(x) = λa.J(a x),       H(u) = λa.J(u a),       C = λx.L(x).

J inserts one payload into the initial stage of the list. All the literal list ends are fixed and convertible to a single answer c. The classifier is injective on closed classes and **every choice** gives c at C. This follows there by printing all programs passing the [two tests](closed-choices.md#1-which-programs-agree) at Ω and Ω Ω, with further entries from short proofs. Here Ω = (λy.y y)(λy.y y). The printed ends meet the prefix average bound of [Exceptional feedback §1](exceptional-feedback.md#1-hypotheses-and-result) with b = 2. Each has a path whose first n prices sum to at most 2n at every n. A step of price j from W to Z means that the first weak head abstraction of W compares to L(Z) within j parallel rounds on the left.

Write d(M,N) for the least number of parallel β-rounds from M to a common reduct with N, or infinity if none exists. The right path is unrestricted. Costs add along a chain. Advancing the left along reductions is free, by filling a rectangle with the parallel diamond. After a charge on the left this last rule applies to the **remaining** budget. At a fixed point x write ρ_F(x) for the limit of d(x,Fⁿ x)/n. Subadditivity gives the limit. A change of representative costs a constant. An open equality between two one-variable templates also costs only a constant on their n-fold iterates, using one open join simultaneously in all layers. See [Binary spellings §1](binary-spellings.md#1-rate-on-a-periodic-class).

Fix an integer p > 4 and h = p−1. Write I = λx.x, use h successive arguments I in Iʰ and write λbʰ for h unused binders. For any closed tag t put

    R = λbʰ r x v.v H(r Iʰ r x)
    P(t) = R Iʰ R t                         Xₚ(t) = H(P(t)).

Independently take the closed β-normal code Q of λu.H(u), obtained by putting j in front of each application recursively, then abstracting j. Use D(q) = q (λu v.u v).

    N = λbʰ r q x v.v (D(q) (r Iʰ r q x))
    W(t) = N Iʰ N Q t                       Zₚ(t) = H(W(t)).

Both payloads P(t) a and W(t) a reach a applied to the corresponding fixed point. Thus Xₚ(t) and Zₚ(t) reduce to L of themselves. The [nonnormal controller proof](exceptional-feedback.md#5-separation-with-nonnormal-recursive-programs) applies to X, and [Binary spellings §§4–5](binary-spellings.md#4-a-family-with-a-prescribed-period-and-rate) at m = 1 applies to Z. Within **each** family equality at fixed p is exactly equality of tags. No member is equal to any list end.

Here are details of the cost facts used below. The [stage comparison](inner-delay.md#2-the-open-argument) follows the payload in a reduct of λa.J(q). Comparing with L(y) gives a comparison of q at the original left budget with a y or a E for a literal end E. For another arbitrary payload on the right, the first alternative uses that payload instead. The selected position survives once. When a payload is inert at the head one may first reduce the surrounding stage with a fresh variable for it. This records the same position.

* For Z use the half N as written. For X allow independent reducts R₁,R₂ of R in the call R₁ Iʰ R₂ t. Also allow the surrounding H to reduce with a placeholder for the payload, then insert the payload at its surviving position. These are precisely the variants needed from the nonnormal controller proof. Under the binders of R the payload has variable head and is normal. Hence reductions of R change only the surrounding stage.
* To meet a term headed by a, the left payload must pay p rounds, discarding h arguments and feeding r. At that instant arbitrary reductions of t and both halves are allowed. For X, advance freely through the two next contractions. The result is a applied to a new variant. The first half supplies the new surrounding stage, and the second half supplies **both** new halves. For Z advance through the remaining contractions and decoding. This gives a applied to Zₚ(t′) for a reduct t′ of t. Neither calculation restores earlier syntax for free.
* Thus a comparison to L(y) yields a comparison of the next variant to y at cost smaller by at least p, since an end is impossible. Iterating gives the lower bound np at Lⁿ. For X the upper bound is np+2. Expand the next R Iʰ R under the pending binders using p rounds each time. Afterwards contract all n tag applications in one round and the n applications to the observation letters in another. For Z the previous bound is np+7. Both rates are p.

## 3. A cut that reaches X

Take A = λu.H(u) and B = λx v.v x. We have A(B z) = L(z) openly and B(A r) = λv.v H(r). Use g = B ∘ A. For each t set

    V_f = λbʰ r x.f (r Iʰ r x),       Yₜ = λf.V_f Iʰ V_f t.

The letter p is suppressed in Yₜ. At free f the body head reduces to f applied to the original body. Thus Yₜ is a choice. After substituting g, each V reduces to R, so

    A(Yₜ g) = Xₚ(t).

This gives both injections claimed for X, since B is inverse on fixed points. In the other order Yₜ C = c. The distinction concerns the cut inside the computation. An arbitrary change of spelling by open β-equivalence would preserve the rates at each fixed class.

For a fixed p, the calculations Yₜ g are one closed family. At **any** F with a classifier distinguishing all its fixed classes, for **every fixed cut** and every p these transfers have to be independent of t. The example shows why agreement of all choices at the original operator alone does not supply that conclusion.

## 4. Every choice misses Z at this cut

More generally assume that D₀,E₀ are closed terms with

    D₀ w = λa.J(d₀(w,a))     openly in w,
    D₀(E₀ x) = C x            on closed arguments.

Here d₀ is any template in w,a. Set g = λz.E₀(D₀ z) and take D₀ literally as the abstraction of the displayed right side. This change is legitimate by open equality if the outside operator has an abstraction reduct. In fact it must have one. A closed zero, meaning a term with no abstraction reduct, cannot take an argument and then reach a binder. At an abstraction η-expansion is just β-conversion. Thus changing D₀ in g and in the output preserves the terms up to β.

Say that y(f), open only in f, is productive if it exposes arbitrarily many nested unary f heads. We claim

    D₀(y(g)) ≠ Zₚ(t)                         for every productive y and closed t.

First, **d₀(E₀ z,a) reduces to a z openly**. At Ω projection gives equality with a Ω or with a list payload a E. The latter implies C Ω = C E, impossible by injectivity since all ends are abstractions up to β. The former gives reduction to a Ω by rigidity. Lift that reduction with Ω marked. A mark cannot supply a binder and reduces only to itself. It can survive only at the whole Ω position. Losing it would give C x = C Ω for every closed x. This proves the open reduction.

By weak head factorization take successive literal weak head prefixes

    yᵢ(f) →* f yᵢ₊₁(f),        y₀ = y.

The next term is again productive by confluence. If the claimed inequality fails, every D₀(yᵢ(g)) represents the same Zₚ(t), by the factorization equation and injectivity of C. Minimize the directed cost from Zₚ(t′), over t′ =β t, to one of the **literal** abstractions λa.J(d₀(yᵢ(g),a)). Projection compares W(t′) a with d₀(yᵢ(g),a) at no greater cost. A comparison with any a E would make Zₚ(t) equal to an end after the p-round charge.

**Early meeting.** If fewer than p rounds have been spent on the left spine, every subterm with divergent head computation is inside the final tag of the call. Indeed N, I and Q are normal, each operator prefix still waiting for a further argument can expose a binder, and the entire payload reaches head a. The pending halves after dropping some unused binders remain normal.

Mark the bodies J(…) under the observation binder in all the displayed D₀ copies inside g on the right, leaving the exterior d₀ unmarked. A [stage](inner-delay.md#2-the-open-argument) has divergent head computation even after arbitrary substitutions for the observation and payload. Each block goes to another block without asking either one for a binder. The same property holds for every reduct by confluence. Hence no marked region supplies an outside redex. Substitution can copy a region, change its fillings or discard it. At the common endpoint all surviving marks must lie inside the tag. Replacing the regions by Ω at the source replays all exterior steps, deleting interior steps. The endpoint is the same early stop with some new closed tag s. The tag is in an application spine outside binders and replacing whole regions by Ω preserves closure.

Put D′ = λw v.Ω and g′ = λz.E₀(D′ z). On the right the new value is

    d₀(yᵢ(g′),a) = d₀(E₀(D′(yᵢ₊₁(g′))),a) = a (λv.Ω).

On the left completing the pending computation gives a Zₚ(s). This is impossible. The reduct L(Zₚ(s)) retains its bound observation letter at the surviving payload in every reduct, whereas λv.Ω is rigid and lacks it.

**Late meeting.** Otherwise pay p and advance the left freely to a Zₚ(t″) for t″ =β t. On the right first expose head a, then run the argument to its first binder. This gives exactly λa.J(d₀(yᵢ₊₁(g),a)) as that first abstraction.

To verify this last assertion, start with d₀(w,a) and fresh w,z. Permit an extra step at the head of the current spine from w to E₀ z, keeping all pending arguments. On substituting E₀ z for w these extra steps do nothing, all other steps are ordinary weak head steps, and no two extra steps can be consecutive. By the open reduction above and exact factorization the run reaches a with one argument and that argument then reaches **bare z**. No earlier head demands z. Substitute yᵢ(g) for w and D₀(yᵢ₊₁(g)) for z in these two runs. Each extra step becomes the productive prefix followed by the contraction of g. The prefix is still valid under a pending stack, since before exposing f the open prefix never exposes a binder. This applies independently on every duplicated demand. The final bare z becomes D₀(yᵢ₊₁(g)) with empty stack. One contraction gives the stated first abstraction.

[Exact factorization](../research/claims/C019.md) first at head a, then at this abstraction, now gives a comparison to the next literal target at the remaining cost. That contradicts minimality. This proves the claim, including at the cut in §3 with d₀(w,a) = w a. By the two tests, y(f) = Y f is productive for every choice Y.

In particular B(Zₚ(t)) ranges injectively over solutions missed at B ∘ A. The two families remain disjoint even allowing different p. The proof uses a literal divergent stage inside D₀ before supplying its input. It does not establish the omission for arbitrary factors.

## 5. Changing the operator on open inputs

Let U be **any** closed operator with U x = C x on every closed x. This hypothesis need not identify U and C at a free variable. Let M be any of the left variants in §2 at cost p. Then there is a constant k, depending on the presentation of U, such that for all n and all closed y,

    d(M,Uⁿ y) ≥ np − k.                                                 (1)

In particular ρ_U at either kind of fixed point is at least p. No equality of rates across pointwise changes is presumed.

**Choose a template first.** Apply [Exceptional feedback §3](exceptional-feedback.md#3-exposing-one-occurrence-from-pointwise-agreement) to the constant family f z x = U x. Its required zero outside the ends exists, for instance Ω. In its construction R under the initial λa has a selected occurrence a d(z,x) with d(z,x) reducing to x openly. Reduce just there and specialize the unused parameter as in that proof. This gives an open presentation V(x) = U x with the selected occurrence **literally a x**. For any closed y, replacing this occurrence in V(y) by a w gives L(w) up to β for every closed w. Indeed the second equation of that construction holds with the replacement parameter free. Apply it to λv.v w and contract its application to a. The other occurrences of y may remain. We use this actual V in every layer.

**One step.** At a comparison of M to V(y) within i rounds on the left, track the selected a y on the right. Open the two outer binders with the same fresh name a. All descendants of this mark are a y′ for reducts y′ of y. The left payload has one surviving position, with its internal reduction costing at most i. Its form up to the final application to a is a closed term applied to a. After consuming a it is a applied to a closed term. Consequently any right mark meeting this payload must coincide with it. A strict ancestor a y′ could only contain the free a at its bare head. A strict descendant using a would have to be inside the bare occurrence or in a closed subterm.

If the positions coincide, the left has paid p. Advance freely as in §2 and strip a. There is a new left variant comparing to y within i−p rounds.

If they are disjoint, at the common endpoint change every right mark to a Ω. This works also for zero marks. The resulting term is a reduct of the corresponding edit of V(y), hence is convertible to L(Ω). Continue the edited term to a join with L(Ω). Replay the same exterior steps on the unedited term, ignoring steps inside the edits. Both a y′ and a Ω are inert, with only the fresh observation letter free. No binder under that letter can capture it. The left distinguished position still survives, disjoint from all changed regions. In particular no claim about the left budget is required on this extra path.

Here we need the [position comparison](exceptional-feedback.md#2-two-facts-about-marks) with edits open only in a. To spell out the extension, the two terms after the continuation agree off disjoint regions with inert head a. The path to the selected left payload is unaffected since neither it nor any ancestor lies inside an edit. Apply the stage and tail comparison on that path. The tests on application, pending binder and variable use the same constructors on both sides. The off-path test on whether an operator of a tail can reach a binder is unchanged too. A reduction to a binder there replays outside the edits in either direction, since a remains free. Thus at the selected position the other term has a reduct of a Ω or a E for a literal end E. No edit lies inside the selected payload either. This gives an ordinary comparison of that payload with one of these terms. Completing the charge would identify the corresponding fixed class with Ω or an end, impossible.

This proves the one-step drop. Apply it n times to V nested literally, allowing any final closed y. Finally use a fixed open join between U x and V(x) simultaneously at all levels, paying at most k on the U side. This proves (1). Taking a free change of the right template in the one-step comparison itself would be unsound.

## 6. A sharp bound uniform over the cuts

For productive y(f) write cₙ for the least parallel rounds to expose n nested unary f heads with **any** tail. Let g,T be closed. Assume a constant k′ works at fresh z for all n with

    d(T(gⁿ z), Uⁿ(T z)) ≤ k′.                                            (2)

If T(y(g)) equals Xₚ(t) or Zₚ(t), then

    cₙ ≥ np − O(1).

Indeed start at the literal family member, pay a fixed cost to compare to T(y(g)), then cₙ to reach T(gⁿ u) for some closed u. Apply (2) by substitution and use (1). No equation on u or test of its periodicity is needed.

In particular take **any** A₀,B₀ with A₀(B₀ x) = C x on closed x. Put U = A₀ ∘ B₀, g = B₀ ∘ A₀ and T = A₀. Contract all composition wrappers simultaneously in the two expressions of (2). The resulting words are identical, so k′ = 1 suffices. Additional open cuts are allowed, with any open change of presentation between them. Each costs a constant by the same argument and simultaneous open substitution. The constants add through a fixed finite chain.

For actual periodic points an open cut preserves rates in both directions. The cost at the transferred point is at most the original cost plus a constant by applying T and (2). Use the opposite cut to return to the next point in the original orbit. All phases have the same rate by congruence in one direction and going around to return. This does not use finite exhaustion.

**Bound for a program.** Suppose the two tests of A108 hold. At Ω let k ≥ 1 be a return length, r the cost of a join from y(Ω) to Ωᵏ(y(Ω)). Then the cost c at index nk is at most nr. Chain the joins for n blocks, so a left reduct has literal prefix Ω repeated nk times, since Ω is rigid. Lift this left reduction to the open term, omitting steps inside the Ω marks. Each leading head must lift to f. A mark cannot cover a whole nonempty prefix because Ω cannot equal that syntax, or occur properly inside the displayed Ω since its proper subterms are normal. A literal Ω instead of f contradicts productivity by confluence, first at the outermost head and then successively under f. The lifting costs at most the original number of parallel rounds.

It follows that kp ≤ r whenever the program hits a member at p under (2). Every finite list of choices therefore misses **both entire families at every sufficiently large p**, even allowing the cut or chain to depend arbitrarily on the requested answer. At the cut of §3 the bound in terms of cₙ is sharp for Xₚ(t). Before substituting g, the same pending expansion for Yₜ f takes np rounds plus one simultaneous tag round to expose n unary f heads. Thus cₙ/n tends to p.

**Why the cost in (2) matters.** Even open intertwining by a closed injection does not suffice. Take g = I and T = λz.Xₚ(z). Its fixedness calculation works openly in z. We have T(g z) = C(T z) and injectivity on all closed inputs. Any choice at I is sent to a member at p, including the choice with body (λx.f(x x))(λx.f(x x)) exposing n heads in n rounds. Thus even iterating a valid open intertwining can require unbounded left cost. In fact at each closed z the rate gives slope p, since gⁿ z contracts to z in one parallel round and advancing this left input is free.

## 7. What the bounds leave open

The display in §3 supplies one family of rotations that would have to collapse at any finite row. Section 4 proves that even when this family supplies infinitely many classes, an entire other family can escape all choices at the same rotation. Section 6 treats all pointwise cuts at bounded program cost, with the cost bound independent of the cut. It does not handle arbitrary costs and arbitrary factors together. Even two normal factors can form the classifier on composition. For instance take λu.u (λa b.a b) and the abstraction in x of the normal code of L(x), with x left free in the code.

For the general problem we need a reason that at a hypothetical finite F with more than one class, **some** cut and **one** closed family of choices give different answers as the parameter varies, or a different way to reach the missing solutions. No such implication from actual exhaustion is proved here. A concrete next test is whether the Z family stays outside *every* pointwise cut, including cuts splitting the program between two normal factors.
