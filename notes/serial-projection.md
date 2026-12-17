# Repeated projection really can advance one print

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7790092382) · [Register](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7790426433) · [Review and checks](../reviews/serial-projection.md)

**Result.** In the [two-list construction with the spine numeral](key-projection.md#3-replaying-a-comparison-at-a-free-base), a single finite fixedness proof can drive arbitrarily long chains of identity contractions inside **one and the same** stored G print. Each contraction sends both its argument and result marks to the next contracted binder. There is unbounded directed cost even allowing arbitrarily many free list expansions before counting parallel rounds. The example uses an actual approved trial and works after the print has decoded. It does not drive arbitrarily many steps of the initial numeral test.

**What this costs in the separation proof.** There are two comparisons at such a key W. The cost from the default B to W can go to infinity, yet the saving from starting at W instead of B when comparing to the protected key A stays bounded. We prove both results for the very same price. The saving is all the separation argument needs. We also test counting only chains carrying both marks. Even in the example, the price of a particular chain need not be the price of a best join.

These are ordinary arguments in finite untyped λβ. We use the stated list, gate, route and negative-test results of [Key feedback](key-feedback.md), [Stored keys](stored-keys.md) and [Key projection](key-projection.md). No separation assumption is made. The unrestricted program still has at most two closed fixed classes including divergent terms. Whether it has two is open, as is [Q001](../research/problem.md).

## 1. Two prices and the needed inequality

Use installed lists. Write Ω = ω ω with ω = λv.v v, I = λv.v, K = λu v.u, and ⟨u,v⟩ = λs.s u v. Use the unrestricted program of Key projection §4, with

    F x = ⟨G x,J x⟩,    B = G Ω,    A = G P,    S = Y₀ (λx.⟨B,J x⟩).

Here Y₀ is an ordinary fixed-point combinator. The protected gate P = Q E opens with a recursive call R →* P. The first field of any abstraction reached from P or R reduces to a common term with A at cost at most c₀ on that field. Take c₀ to bound the individual steps of the fixed decoding to A. The canonical route follows R in J. A is equal to B exactly if P = S. At every G address k take

    Nₖ = λh.h I … I    (k+1 operands),     s(t) = λh.t h I,
    V(t) = t I C t K,       C = λu w.w decoder(u) I.

The two endpoint programs use their respective decoders. In J each new payload is a pair with first field copied from a threaded parameter initially B. A finished field has the normal generators, normalized indices, protected wrappers and tails of the [forest calculation](finite-without-return.md#2-normal-generators). An exterior expansion completes a stage or terminal block and normalizes new indices. It does nothing in existing payloads or parameters and leaves each new payload raw.

Write d for directed distance to a common reduct, charging only the first arm. Our first d counts ordinary parallel rounds. For finished G fields put

    D(W,Z) = min { d(W′,Z) | W′ obtained from W by exterior expansions }.

Allow no expansions as well. Our second d counts the chains of §2. For that choice D is defined by the same formula. We use no triangle inequality for D. With either convention set h = D(B,A), working under a collapse. The extraction is

    d(x,P) ≤ h−k−1 = L                                                     (1)

for some trial of index k with literal output x. We detail the comparison below.

Use a fixedness comparison with the conventions of [Key projection §1](key-projection.md#1-reductions-to-keep).

    a : x →* T(U),        b : x →* U,
    e₀ = id,              eᵢ₊₁ = b followed by (eᵢ/a) restricted to U.        (2)

Here T(U) has a finished J and a designated old wrapper containing U. The sites are all the threaded parameters and all first fields of the other, exposed pairs in J. Each starts at a certified reduct of B. The slash takes residuals, with no newly available steps added. In completing the J exterior keep the exact endpoint in U. For each site copy W after eᵢ/a, including copies used in new auxiliary pairs, suppose that W is a finished G field and

    h ≤ D(W,A) + g                                                        (3)

for a common g with k ≥ g+c₀. This is enough to exclude this trial as the source of (1). Nothing here requires a bound on D(B,W).

Indeed transport the canonical route from P to x with a witness via eᵢ followed by a path of cost at most L to a reduct of R, starting at i = 0. Project over a. Complete the initial part eᵢ/a as indicated and project the suffix over the extension. A choice outside the old U would put an abstraction reduct of R at an auxiliary, possibly newly printed. Its first field is obtained from W at cost at most L. Thus D(W,A) ≤ d(W,A) ≤ L+c₀, contradicting (3). This uses the actual histories of the choices as in [Key feedback §4](key-feedback.md#4-routes-under-a-directed-bound). Restrict at the old U and prepend b. This gives exactly the next witness. Inducting simultaneously on finite lengths, all these routes agree and the initial route shifts to itself under the comparison. The three splits, interval bound and negative searches of [Stored keys §§2–3](stored-keys.md#2-the-same-child-at-each-comparison) then give a contradiction. That part needs the shift, with no further use of the price.

If W has yet to be finished, the same proof works with a specified further reduction to a finished field satisfying (3), projecting the suffix over it. Such extra reductions must leave U alone. Once the initial J exterior is finished, further J expansions only copy its parameters. The special S trial with a literal key B is excluded directly since k ≥ c₀. More generally a separated version can require certificates of (3) in all its ordinary trials with the indicated padding. Coverage is then an additional obligation.

## 2. Counting only transmissions of both marks

Call an event charged if some simultaneous closing of its free names makes both the abstraction and operand β-equal to I. Put a fresh result mark and a distinct operand mark on their respective roots at every contraction. Marks on the contracted binder go to both roots. The application marks go to the result, and a substituted occurrence's marks go to the root put in its place. Use union throughout. A chain consists of charged events in chronological order, each sending **both** of its fresh marks to the binder contracted at the next event of the chain. Allow intervening contractions of any kind. Use the greatest chain length, counting events, or zero if empty. This definition charges an isolated charged contraction once.

**Projection.** A chain on a path projected over any reduction maps to a chain on the original path. Use one distinct stamp per original event, temporarily giving the same two marks to all its residual copies. Across each prefix of the original path compare

1. taking that prefix and then the opposite residuals, with the latter introducing no fresh marks,
2. taking the other initial path without marks, then the projected prefix with the indicated stamps.

The second reading is contained pointwise in the first. For disjoint steps this is commutation. Across a step in the operand, the marked result root stays on the reduct root and any markings from substitution are added there by union in either order. Across a body step use substitution, which commutes with adding a prefix at the body root and at occurrences replaced. These are the [ordered history squares](labelled-cut.md#1-setup) with just the two kinds of marks retained. At coincidence the projected step is missing, which can only lose marks. For a development of copies use the same squares successively, including for nested copies.

In the first reading a surviving residual has unchanged binder marks up to its contraction. Even substitution at the root of an old redex adds to the application, never directly to its binder. In particular a copy contracted earlier in one projected group cannot pass that group's fresh marks to the binder of another copy. Equivalently, follow the opposite residuals across the development of the group. Old binders at the remaining positions still have no marks of this group, even after contracting an enclosing copy. Thus an actual chain maps in strictly increasing order, and both required marks at each link pull back. Chargedness pulls back because the new components are reducts of simultaneous instances. For concatenation cut the chain once. Marks first introduced on the second part propagate independently of earlier ones. This proves subadditivity and hence the triangle inequality for d by a residual rectangle. Advancing the first term does not increase d.

**Exterior completion for either d.** Given m individual steps out of a finished field, project across m exterior waves, one block at every old stage and terminal per wave. From the new finished source all the projected work is internal to protected positions. To see this, treat each original step as one group with its residuals. After j waves the first j groups are internal. Indeed such groups commute through the next expansion by copying entire protected terms, possibly with steps already made inside them. The next group is a development of old redexes on this advanced term. All its exterior redexes are among the first generator redexes of the new wave. The wave consumes those, and its block completions transport internal work into the indicated positions. This proves the induction. For a pair also allow untouched-by-expansion work in its other field and the independent interiors of already exposed auxiliary pairs. A scheduled parallel round can be treated as a sequence of individual steps for the wave count, keeping its original parallel grouping for the price.

This gives a continuation from the given endpoint by the opposite boundary with the same additive histories. An old wrapper moves once as a unit, so its interior endpoint is exactly the scheduled one. Internal work at a chosen closed key now costs at most the full path price. No outside substitution enters it. For a wrapper payload with enclosing names held free, the same assertion uses those names free in both comparisons. One cannot remove actual substitutions and infer this bound for an arbitrary open template. In particular I K is free but I z at a fresh variable is charged. These completions justify the projections in §1, including copies of parameters from before a new J print.

**Extraction.** Take a minimizing first source in D(B,A) and apply the exterior completion to its priced arm. The old wrapper of P from A must meet a payload in the final forest. The original Ω and all outputs equal to Ω are excluded by the abstraction of P. Consequently from a literal V(Nₖ) there is a path of cost at most h to a reduct of P. Use the [gate stop calculation](key-projection.md#3-replaying-a-comparison-at-a-free-base). Before release the only redex is on the spine and the last argument K prevents matching P. Each of the k+1 successive I I contractions marks the returned identity binder with **both** fresh marks. They are a chain and they need separate ordinary rounds.

Immediately after the last one the only redex is I C with both marks on its binder. Every later redex has both of those marks on its binder. Indeed an old residual retains them, and any new redex has its binder either at a result root or at a substituted operator root. Both receive the marks. Thus any charged chain in the suffix can be prefixed by the k+1 events. The suffix costs at most h−k−1 also for this price. Advance its initial spelling I C Nₖ K to the literal output x by the stipulated decoder, projecting the suffix. This proves (1). With ordinary rounds this last argument just uses the serial prefix. In either case the minimum can vary with the price.

The list and gate dependencies here include literal decoding by the bracket compiler and the exterior and route comparisons of the earlier notes. A numerical proof check can use individual step bounds throughout. If changing an allowance, use it in the program from the start. The examples below work with any such fixed padding.

## 3. A register with forced charges

Use the following closed terms. The letter T here denotes the displayed constant, unrelated to the comparison context.

    T = λz.I,     Λ = λd t.⟨t,d d s(t)⟩,     d₀ = Λ Λ T,
    p(v) = ⟨T,v⟩,            dₙ = pⁿ(d₀).

One turn opens the pair and contracts T z and then I I under the binder in s(T). The result is p(d₀). Repeat on the terminal d₀. The returned identity binder in T carries both marks of the I I. At the next turn the step at T z carries these to the operator of the next I I. This gives n linked charges in n turns.

In fact for both prices

    n−1 ≤ d(d₀,dₙ) ≤ n            for the chain price,
    n−1 ≤ d(d₀,dₙ)                for ordinary rounds.                     (4)

For the first upper bound the other three steps per turn are free. Λ has two binders, the next binder returns a pair and T has two binders. To prove the lower bounds, project the priced arm over n bare openings, leaving all successor expressions unreduced. Read the nth first field, counting from one. It starts at sⁿ⁻¹(T) and must reach T since all n first fields from dₙ are this normal form.

Here is why reducing sʲ(T) to T really costs at least j. First peel the nested successor applications **under** the outer binder, giving λz.I I … I with j operands. This peeling does not contract I I. It is a forward reduction, so the remaining distance to T is no larger. Now only the leftmost I I can contract. Its returned binder has both marks for the next step and no step can be skipped. This proves (4), including for arbitrary joins. In particular the two-mark price can grow in an ordinary closed register, without a change of its β-class.

## 4. Putting this register in a single actual G print

For a term r use a normal controller and the literal call

    Y = λy v z.⟨Gᵛ[y y v z],Jᵛ[y y v z]⟩,        X(r) = Y Y I (Ω r).

Use the installed forest templates for the square brackets. Superscript v guards the head application of each initial stage and terminal with v, so f f becomes v f f and g f becomes v g f. Inside the stored B do the same and write v ω ω for Ω. Leave normal generators and numerals alone. The old input occurrence under its wrapper is literal, including in J. All this syntax is normal on the free parameters. Substitution of I followed by the indicated identity steps installs both lists, without working in either old input. Hence

    X(r) →* ⟨G[X(r)],J[X(r)]⟩

with precisely the same call. Every closed r gives a fixed point. No reduct of X(r) is literal P. Before the pair binder each weak-head stop has last argument Ω r, with no normal reduct E even after internal work. Afterwards a binder cannot reach the application P. Use exact weak-head factorization.

**Approval.** Use this direct comparison with b empty. At every early descent the old J input can be taken literally X(r). The head steps above expose its wrapper and no interior work is necessary. Every negative search is genuine since a positive test implies a reduction to P. The sites are bare B. Thus X(d₀) is printed at some sufficiently padded G address by the existing program, even using the graph restriction of Key projection. We require no guessed proof of X(d₀) ≠ P modulo β.

Start at B. By exterior expansion reach one such print, with every other print still raw. For instance open a front at each successive deeper stage reached by following the old input, using the front endpoints for trials. Normalize the new indices. Decode just that print to the literal X(d₀). Denote the resulting field by W[d₀], with hole only at the operand of Ω in this call. It follows that

    B →* W[d₀] →* W[dₙ]                for every n.

**The outer comparison.** Write J_c[u] for the installed second list with both initial key parameters c. With the same literal W define

    Z = λy r.⟨G[y y r], J_{W[r]}[y y p(r)]⟩,       x = Z Z d₀.

For a take just the two controller steps. Its old J payload is U = Z Z d₁. For b take the one turn in the argument of x. This is (2) and x is fixed by F, since W[d₀] is a reduct of B and U a reduct of x. There are no initial auxiliaries. Every eᵢ performs i turns on the datum. Indeed the projection over a copies the path into each W and places it under p in the selected payload. Prepending b supplies the first frame. This proves the induction, with actual steps in their original order. Each parameter now holds W[dᵢ]. There is no scheduling of payments in advance of a print.

The outer comparison too can be used with unrestricted negatives. Each early input with this choice has the form Z Z dⱼ, possibly with the indicated further turns pending in the datum. The squares open the controller with the advanced argument and keep the old wrapper. At each such input the pending argument has a pair reduct with a rigid variable head under one binder, excluding the two initial binders of E. Thus again no root search can give P. This explains why the example matters for a test on **all** supplied comparisons. It does not require that the class have no simpler comparison.

## 5. Unbounded distance, bounded saving

**Unbounded distance for ordinary rounds with free initial expansion.** For every p₀ only finitely many n satisfy D(B,W[dₙ]) ≤ p₀.

First every reduct of W[dₙ] contains a reduct of dₙ. To see this put a fresh z in place of Ω dₙ in the distinguished call. There is a cofinal sequence keeping z. In one wave on a finished forest develop the old payloads and complete all old blocks. At a distinguished call Y Y I z, full development just contracts Y Y. Extend that step to the displayed installed pair with two untouched new calls. In subsequent waves repeat on the distinguished first field, using ordinary full development on untracked subterms. At installed pairs and already present wrappers the heads are permanent. At a containing stage in either tracked G, complete its block with the advanced old payload. Thus each wave extends full development and again exhibits the call under the old wrappers. Cofinality by parallel triangle implies that no reduct can lose z. Restore Ω dₙ. A reduction projects to the open term by ignoring work inside its copies, since they never supply an abstraction. Therefore a surviving copy contains a reduct of dₙ. In particular it contains n consecutive nested literal pairs down second fields.

On the other hand, after **any** initial exterior expansion of B complete p₀ ordinary forest waves, using full parallel development on old payloads. The length of such a nest anywhere in the result is bounded independently of the initial expansion. A pair starts at an abstraction. The field binder has a stage body, and the stage, tail and wrapper scaffolding has no other abstractions outside the fixed generators, indices and payloads. The generators are fixed finite syntax, and the spine numerals have bounded pair nesting. For k < p₀ only finitely many raw payloads and their first p₀ full developments occur. At k ≥ p₀ the guard has not released. The remaining spine has only numerals, identities and the fixed code and final argument as parts, again with bounded pair nesting. The original Ω cannot contribute a long nest. These bounds also cover new prints born during the p₀ waves. By cofinality with the round bound, a common reduct costing at most p₀ from that initial expansion continues to this very forest. This contradicts the demand for n pairs for all sufficiently large n.

This argument proves a lower bound at the entire stored field, in contrast to merely counting a scheduled path. It does **not** prove unbounded distance at the entire field when counting only the chains of §2. Then an unbounded amount of work could take place inside an earlier decoded print. For that price we have the actual projected chains and the best-join lower bound at the datum (4).

**Bounded saving for both prices.** Assume h finite for the corresponding choice. For every closed r one has

    h ≤ d(X(r),P) + c₀.                                                    (5)

Otherwise take a cheaper witness. In the direct opening of X(r) the parameters are B. A choice outside the old J slot would imply h ≤ d(X(r),P)+c₀ by the comparison of §1. The old slot has the same X(r) and inherits the route at no greater price. Thus every finite length of this route chooses the designated old slot. There is a finite display on the route ending at literal P by the [canonical route property](key-feedback.md#4-routes-under-a-directed-bound). Its first level, if any, passes to a display one shorter at X(r) by the [forward cut](labelled-cut.md#2-direction-of-the-cut-comparison). Here the early wrapper is already literal a X(r) in the guarded J template after the three controller applications. Its head stays free, the old occupant travels whole, and agreement on the transported choice identifies it. The same argument applies to the transported tail. This would give a root reduction to P, which §4 excludes. This proves (5) without estimating the depth of the display.

**Exact orientation of the minimum.** Put the trial endpoint at the front and the Ω endpoint at the terminal, as in §4. For each raw front print V(Nⱼ) we have h ≤ d(V(Nⱼ),P). Expand the same j ancestors toward the old input in B and A. Now expand the front of B and the terminal of A. The two resulting forests agree off the two compared slots by [the literal link calculation](finite-without-return.md#2-normal-generators). In one slot compare V(Nⱼ) to P. In the other the B side is Ω, and the A side reduces to Ω at no cost to B. The common closed normalizations of indices belong to the exterior expansions. The same internal path in the wrapper has the same price. Conversely the extraction in §2 before dropping the guard gives h ≥ d(V(Nⱼ),P) for some j. Thus h is exactly the minimum of these directed costs, for either convention.

Read the old P of A in a minimizing comparison from W[r], taking exterior waves as in §2. If it meets a raw front print advanced in the comparison, that slot's payment is at least h by the exact orientation. A terminal printing Ω and the original Ω are impossible. The only other case gives (5). This proves

    h ≤ D(W[r],A) + c₀.                                                     (6)

In particular (6) holds at **every** W[dᵢ] in (2). For ordinary rounds this proves the claimed contrast between reaching and starting at the advanced key. It also covers arbitrarily many simultaneous replacements of raw slots by X(r) with independent closed arguments, provided the remaining slots are raw or Ω. The same proof uses only the one matched slot.

## 6. A finite check and where to resume

For example, mark disjoint closed subterms in x. Require b to work only inside them. Track the resulting boxes on U. Require a to treat the original boxes as opaque, with the following two finite checks at its endpoint.

* Every surviving copy in the selected U lies within a box of the b reading of U, allowing equality.
* Each site is a finished expansion of B as in §5, with the only changes from raw slots being calls X(r). The copies there occur only inside their closed arguments r. Supply the paths from B as before.

Then all eᵢ work only inside the original boxes. For induction, the projection over a copies or erases internal reductions, and the surviving work in U is still inside the boxes from b. In each site it changes only the indicated arguments. This proves (3) with g = c₀. In §4 take just the last datum of x as a box. Its retained copy is inside the new p frame in U. The test permits every one of the unbounded chains. As usual require enough padding, here k ≥ 2c₀. This excludes the tested comparison as a source of (1). The certificate may also be used in a restricted program, but supplies no general coverage proof.

**Scope and next question.** A cycle of origins, survival of the two signs in ordered histories, even actual transmission of both marks along an arbitrarily long chain in one stored print, all occur in §4. Reordering list openings cannot remove the best-join obstruction for ordinary rounds. Testing whether the initial countdown alone can be advanced would still leave previously released small indices. Freeze the attempt to prove a general bound on all projected work in a print. The open issue is whether an unbounded *saving* can occur in (3) at a trial forced by (1). In particular, when the matching location is a previously decoded print advanced by the comparison itself, can one always restart its negative test with bounded loss as in (5)? Agreement on a named family alone would not decide the original fixed-point count.
