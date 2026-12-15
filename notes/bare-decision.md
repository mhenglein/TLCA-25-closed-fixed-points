# Recognizing one fixed class from a join

15 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7725645668) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7725937154) · [Review](../reviews/bare-decision.md)

Use ordinary finite λ-terms and β alone. Consider either of the following two problems.

| Terms | B(t) | Δ |
|---|---|---|
| Only f allowed free | f t | λx.f(x x) |
| Closed | λk.k t | λx k.k(x x) |

The binder k is fresh. Write D = Δ Δ, so D → B(D). We ask whether X =β D on the promise X =β B(X). The second problem concerns actual closed fixed points of L = λt k.k t, with no requirement that X arise by specializing a choice.

**Results.** Suppose given a join

    X →* U,                  X →* B(U).                                 (1)

Such a join always exists by confluence and the rigid shape of B. For arbitrary productive X we can decide X →* Bʲ(D) for any **specified** j by observing only through layer j+3, numbering from zero. For (1) there is a computable bound on the j needed when a matrix for the **first** path has full column rank. This includes every first path without copying. The second path is unrestricted. A finite graph gives a further test, allowing ambiguous copies. These are ordinary proofs.

The method does not require a reduction repeating with changed parameters as in [A133](bare-seed.md#3-a-finite-test-with-changing-arguments). We do not know that the resulting promise contains any class outside all such presentations. We have no decision on arbitrary joins. Even a decision in the entire first row would have a specific limitation for [TLCA 25](../research/problem.md), explained in §6.

## 1. What four layers decide

Use the unshared [closure machine](pointed-tests.md#1-the-cost-of-an-observation). It visits each application to push an unevaluated operand, each binder either to pop or to display, and each variable to follow one binding or to display a rigid name. Open displayed binders with fresh rigid names, using a distinct binding for each pop. Retain the environments on descent. Call X productive if the following procedure continues indefinitely.

* In the first row run to f with one pending argument and descend to the stored closure for the next layer.
* In the second row run to a binder, open it, run to that fresh name with one pending argument, then descend as before.

The promise implies productivity. At each finite depth use X =β Bⁿ(X), confluence and weak head factorization at the prescribed displays. The argument at each layer may have to reduce to lose previous free names. In the second row this matters even at depth one.

Consider a completed push with empty stack immediately before it, in the run to f in the first row or **before the displayed binder** in the second. Call it good when the operator and operand closures, after inlining their environments, both equal Δ by β. Then

    X →* Bʲ(D)    iff    there is a good push in layer j.               (2)

For sufficiency, the preceding displays and head steps put the two components in application at that hole of the nested prefix. They reduce to the normal form Δ. This works under all the already opened binders. For necessity transfer the root push of D in Bʲ(D) back across the reduction. A push in a reduct has a corresponding push before reduction, at the same level, with its two components separately equal by β. This is [survival](long-arguments.md#1-a-configuration-preserved-by-conversion), using the reverse direction, which needs no lower bound on length. The same assertion applies after descents. There can be many good pushes. For instance (λx.Δ x) Δ has two at layer zero.

### A finite budget even when a component need not normalize

Run through the display ending layer j+3. For each candidate of layer j use the number of visits in this whole window from layer j as a budget for **each** of the following weak head calculations on each child. Use the actual closures. Stop with a negative answer for that candidate at any mismatch or timeout.

1. Reach a binder, and open it with a fresh name a.
2. In its body check one B display as above, continuing at its argument.
3. Reach a with one pending argument, then in that argument reach bare a.

Each successful test gives equality to Δ by contraction under the opened binders. To verify the budget, suppose both children are Δ up to β. The checks on fresh names succeed without a limit by confluence and factorization to the indicated normal forms. In the actual run the first child consumes the stored second one instead of opening to a. The computation up to the B display is the same. The run of layer j+1 reaches the first use of a with one pending argument. That lookup enters the stored second child, whose first binder consumes the pending argument. Call its freshly tested variable b. It gives the next B display. Layer j+2 reaches the first use of b, with one argument. Its lookup enters the argument stored at the first use of a. The test there for bare a runs with one extra frame until the second use of a. That lookup enters the very same second child again.

Layer j+3 now reaches the first use of the variable of this new invocation. Its lookup enters the argument stored at the first use of b, so the test for bare b runs through the second use of b. Throughout, a rigid test stops at the visit that would follow a binding in the actual run. Additional frames below a calculation are untouched up to that visit. A test for a binder stops at the visit that would pop in the run. Thus all the required finite pieces do fit. This reasoning distinguishes dynamic bindings even when the very same written variable occurs at both uses.

The last observation can be needed by this algorithm. Use X = Δ Q with Q = λx.B(x (Iʰ x)), I = λu.u and h nested applications. The cost of the test for bare b grows with h, but the run through j+2 at j = 0 never visits this work. Replacing Iʰ x by Δ gives a different second half, still with eventual arrival at D. Neither computation of the first three layers visits that argument of x.

Let N(X) be the least j in (2), or infinity. Since the only reducts of D are Bⁿ(D), equality to D is exactly finiteness of N. If X → X′ then

    N(X) ≤ N(X′) ≤ N(X)+1.                                              (3)

The first inequality follows from (2) by composition. For the second, a good push at j forces one at j+1, the push still pending at the first use of a. Its operator reaches that lookup before popping, and it has level zero. Both components equal the second child by the two tests at a. A single contraction can delete only a push immediately followed by its pop, so this new good push survives. For an infinite N use the first inequality. A bound on the change in N alone gives no upper bound on N from (1).

## 2. Keep only visits at height zero

Write wⱼ for the word of static positions visited in X in layer j with empty stack **before** the visit. In the second row concatenate the two segments of the layer, including the displayed binder. Let vⱼ be the corresponding word for U. Every word includes the application pushing the argument of the final head variable. Its visit precedes the variable display, which has stack height one.

There are effective nonerasing word substitutions R and S, from U positions to words on X positions, with

    wⱼ = R(vⱼ),                    wⱼ₊₁ = S(vⱼ).                        (4)

Use the [inverse visit words](diagonal-choices.md#4-from-a-fixedness-proof-to-linear-equations) for the first and second paths respectively. For the second path use just the columns belonging to U inside B(U). After passing the first display there, no setup visit occurs again and the extra fresh name in the second row is unused.

Explicitly, for one contraction replace each retained visit by its original position. At the root of each copy of the operand prepend the position of the old lookup. At the root of the contractum prepend the contracted application and then its binder before any lookup. These words reconstruct the original visits, including the visits on later descents. For height zero omit the prepended binder, which would have height one. Every other inserted visit has the height of the retained visit. A visit at positive height contributes nothing at height zero. Compose in path order. The final letter of each image is the retained visit. In particular for every completed push under consideration in U, the two final letters at its images identify corresponding completed pushes in the two X layers. This is an order-preserving partial matching. For words actually occurring in the runs it identifies **all** such pushes surviving on both sides through U. Their two components agree separately up to β. No matching of deleted lookups is needed.

**If X =β D, both sequences of words are eventually constant.** Indeed both terms reduce to finite prefixes ending at D. In D every layer has one completed push at level zero. After the initial layers it visits the application x x in the same right-hand Δ and uses the same positions for the display. The growing chain of lookups of x is at positive height. So after the first two layers the height-zero words of the literal D are constant. Apply the inverse substitutions.

In addition, at each term there is a **fixed rank** among the level-zero pushes before the indicated display with the following property. From some layer onward the push of that rank is good and grows without bound in length, counting visits from push to pop inclusive. All other completed pushes at that level in the layer have uniformly bounded lengths. To see this, the length in the literal D grows by one per layer after the initial setup, from the repeated lookups of the right x. Pull the push back. The rank is fixed by the constant word and the substitution, since its retained letter has fixed offset. Every other such push is deleted at some step of this one finite reduction. A push deleted by one contraction has length two, and each earlier step changes a surviving length by factors at most four.

In (4), therefore, the late matching through U must send that growing rank at X to **the same rank** at X. Pull back the growing push of U on both paths and use uniqueness of the unbounded length. This conclusion concerns sufficiently late layers. It does not assert uniqueness of good pushes.

## 3. A bound for full column rank

Let d be the number of positions of X. Use the same letters R,S for the incidence matrices with X positions for rows and U positions for columns. Thus R counts the letters in the height-zero substitution for the first path.

**Theorem.** Suppose R has full column rank over the rationals. Compute K = |w_d|. Then

    X =β D    iff    X →* B^(dK)(D).                                     (5)

The right side is decidable by §1. In particular the theorem applies when the first path never duplicates any subterm. In that case the final source letter of each column occurs once there and in no other column. A prefix letter added during inverse replay represents a deleted visit, which cannot also survive without copying.

### Word calculation

Choose a rational left inverse J of R and put T = S J. If X =β D then the counts of wⱼ are eventually constant by §2. They evolve by T, so are constant from j = d. Indeed successive differences eventually vanish, and the kernels of the powers of a d by d matrix stabilize by d. The lengths from that point are K.

For order information assign each letter i a noncommuting variable zᵢ, and to a word w assign

    P(w) = product of (1 + zᵢ) in word order.

The top degree determines the word. A word substitution acts on the polynomials by sending each variable to the polynomial for its image minus 1. This substitution has no constant terms on variables, and its degree-one part is the incidence matrix. Consequently the degree-n part of the image of a difference vanishing below degree n is obtained by applying the nth tensor power of that matrix. This follows by taking the linear term at each of n factors in a monomial. In particular the substitution for R is injective on words, since the lowest nonzero part of any difference survives by the left inverse.

Inductively, the differences P(wⱼ₊₁) − P(wⱼ) vanish through degree n from j = nd, under the assumption X =β D. Degree zero is automatic. Start degree n at j = (n−1)d. The corresponding differences for v vanish below degree n too by (4) and injectivity of the lower tensor powers. Thus at degree n the differences for w evolve by the nth tensor power of T. They eventually vanish. The kernels of powers of this tensor power still stabilize by d. Indeed the image of its mth power is the tensor power of the image of Tᵐ, which stabilizes by d. This proves the induction.

At n = K we have equality of the entire polynomials from dK, as K ≥ 1 and both lengths are K. By injectivity for R the v words are also constant there. Thus the order matching from §2 is identical at every transition from dK on. Its late stationary rank transfers a good push backwards all the way to dK. This proves (5). The converse is immediate from unfolding D.

The same test works if the second path ends at Bᵖ(U), p ≥ 1. Use layers 0,p,2p,… throughout (4), set K = |w_{pd}| in the original numbering and test layer pdK. An equation X =β Bᵖ(X) suffices to get the join and productivity in this version.

## 4. Ambiguous decoding

Here is a weaker hypothesis with an exact test in a finite graph. We describe p = 1. Reindexing as in §3 works without change.

First test whether the row e of all ones belongs to the stable space of

    E₀ = all rational rows on X,
    Eᵢ₊₁ = { r : r S = s R for some s in Eᵢ }.

This is the [row test for visits](diagonal-choices.md#4-from-a-fixedness-proof-to-linear-equations). Take the stable space E and choose a linear map on it taking r to such an s. Evaluation of rows in E on wⱼ evolves by the dual map by (4). If X =β D, all these evaluations are eventually constant, hence constant from d by the same kernel argument. So for e in E it is necessary that |wⱼ| = K = |w_d| from d on.

Now take all words of length K on X positions. From w_d explore edges

    R(v)  →  S(v)    labelled v

when both lengths are K. It suffices to enumerate v of length at most K. Retain the partial matching of §2 by marking the last letter of each substituted block at the two ends. One can simply match **all** these offsets. On an actual path, tracing a good push backwards through a match always gives another good push. Invalid paths can be left in the graph. No requirement of a realizable sequence of environments is imposed.

Call a target offset of an edge new if it is unmatched. Mark an offset i of a vertex w as a possible destination when a **single edge** from w to itself matches i to i. Compute all vertex-offset pairs that can reach a possible destination by following matches, including a path of length zero. Call an edge relevant when at least one of its new offsets belongs to this computed set at its target.

* If no reachable directed cycle can lead to a relevant edge, take H to be the number of reachable vertices. Decide by (2) at d+H.
* Otherwise this bound test is inconclusive. Independently, a reachable graph with no possible destination rules out D.

Indeed in the positive case the actual path from d remains in the graph and eventually repeats a single edge matching a good push to the same offset. Choose a late such push after d+H. Follow matches backwards. If the trace stops before reaching d+H it stops at a new offset of a relevant edge. That edge has at least H preceding transitions, so a reachable cycle leads to it, contrary to the test. Otherwise there is a good push at d+H, as claimed. Taking all offsets is harmless, since an actual matched completed push was never an insertion. An offset matched from the same application in U has the same status relative to the displayed binder on both sides.

In particular if the next word and the matching are determined at each reachable vertex, the test succeeds. A cycle leading to a relevant edge would have to reach a vertex with a single-edge loop. Determinism prevents leaving the cycle, so that cycle itself must have length one. On a fixed partial injection a new offset cannot reach an offset fixed by that injection. More generally a full column rank assumption on R is unnecessary, for example when e passes and all ambiguous positions are inaccessible from the actual starting word.

### An active failure

Use the notation in the first row. Put

    I = λu.u,                  P = λv.(λz.z(z v)) I,
    R₀ = λv.I(I v),            T₀ = λv.(λz.I z)(I v),
    C = λd t.t (f (d d T₀)),  X = C C P,                U = C C R₀.

The first path takes P to R₀. The second exposes f (C C T₀) by head steps and takes T₀ to R₀ by contracting I z under the binder. In the first matrix the body variables of the two I copies in R₀ have identical columns. Their second-matrix column lengths are three and one respectively after deleting the positive-height pop. Thus e is outside even E₁. Both positions are actually visited at level zero in the first layer of U. At the resulting word there is no general unique parsing by R.

This failure is local to the proof. Both terms reduce to a version using I in the parameter and the update, with a directed return. Its answer is negative. At every layer two setup applications are pushed before the first pop. The outer one at level zero stores I, the inner one has positive level. The application of the parameter at level zero stores f applied to a continuation. None can have both components Δ. Apply (2).

**Active ambiguity with a decision.** Now change the update T₀ in C to P. Take every copy of P in X to R₀ for the first path. For the second path perform the head steps to f X and then take those same three steps in the tail. At the two variable columns the ambiguities now agree. Indeed the second map factors through the first by the inverse substitution for the directed return. The recorded check finds defect three and four different loop labels at a single reachable word, all giving the same matching. There are two choices for each of two occurrences of the repeated body variable. Contracting only the initial parameter in the first path gives an easier control. Then the ambiguous variable in the initial parameter is active only at the very start, with no parsing ambiguity in the stationary word.

## 5. Passing from closed inputs back to an open choice

Use subscripts f and L to distinguish the rows, and take Ω = (λx.x x)(λx.x x). For any productive p(f) from the first row,

    p(L) →* B_Lʲ(D_L)    iff    p(f) →* fʲ D_f                           (6)

for each j. The reverse direction is immediate by substitution and contraction under binders.

For the forward direction follow the open head run at f. Replacing f by L gives exactly the same calculations until a displayed f with one argument. Now L consumes this argument and displays a binder, then its fresh name applied to the argument. Descending involves a lookup of the stored argument. Repeating gives the corresponding layers of p(L). In particular the push supplying L with its argument cannot be good, since its operator is convertible to L and L and Δ_L are distinct normal forms. All other candidate pushes before the binder come from the open run, with the same applications specialized at L up to inlining.

By (2) there is a good push, so let P Q be the corresponding application in the open calculation. It is productive, and P(L),Q(L) are both convertible to Δ_L. We use the following one-half argument. Suppose A(L) =β Δ_L and A(f) T is productive for some T. The open A(f) reaches a binder. Divergence persists upon application, and the only possible variable head is f with zero arguments, excluded by L ≠β Δ_L. Open this binder at a fresh z, obtaining W(f,z). Now W(L,z) =β λk.k(z z). In the open head run of W, divergence and head z are therefore impossible. A binder would persist on replacing z by T, contrary to productivity. Hence W reaches f V with just one argument, by the same replacement. It follows by cancellation that V(L,z) =β z z. Direct lifting at an arbitrary subterm would fail, since for example f I (λt.z z) becomes z z at L.

Here V(f,T) is productive. Thus in the open run of V(f,z), head f could have only one argument. This would give a binder at L, inconsistent with z z. Divergence or a binder is impossible by the same specialization. So V(f,z) reaches z S(z) with S(L,z) =β z. We have proved

    A(f) =β λz.f(z S(z)),               T S(T) productive.               (7)

There is a further useful rule. If S(L,z) =β z and S(T) H is productive at f for some filling T and some H, then S(z) reduces to z. In fact an open head f could have no arguments by productivity of S(T) H, hence would give L at the specialization, impossible. The specialization excludes all other cases except bare z.

Apply (7) first to P,Q with remaining expression M(z) and then to Q,M(Q) with remaining expression N(z). Suppress f in the notation. This gives productivity of

    Q M(Q),             M(Q) N(M(Q)).

The further rule forces M(z) =β z, so P =β Δ_f. The second displayed term now gives productivity of Q N(Q), hence of N(Q) N(N(Q)) by the expression for Q in (7). The rule forces N(z) =β z too. Thus Q =β Δ_f. Apply (2) at the same layer to prove (6). This argument uses both halves, including the second use of the second binding.

**Two closed tests.** Take any closed Y for which Y Ω has a positive period under Ω. Then

    Y L =β D_L    iff    Y =β λf.D_f.                                    (8)

Indeed in the forward case Y f is productive. To see this use [the inert substitution proof](closed-choices.md#2-why-the-tests-can-be-repeated) with a changed second test. A positive period gives a reduction of Y Ω to Ω R, since Ω reduces only to itself. Lift to Y f. The operator at the endpoint must be f or a literal Ω, since Ω has normal immediate subterms and cannot occur inside either. Literal Ω is impossible because Y L reaches a binder. Hence Y f reduces to f q(f). Cancellation at Ω preserves the period for q(Ω), and cancellation under the wrapper gives q(L) =β D_L. Repeat. Equivalently use head factorization to get the layers. By (6) we get Y f =β D_f. Since Y L has a binder reduct, Y must have a binder reduct, so we can reabstract f by β. The converse is direct. In fact (6) now identifies the two finite onset indices whenever the left side of (8) holds.

This gives a partial computable classifier total on the following promise. Require positive periods at Ω and L and a passing certificate from §§3–4 for Y L, allowing a change of representative. Search for the certificates and decide the right side of (8) by the left side. One can also just use (5) or §4 on a promised *closed fixed input of L* without any Y. All decisions concern classes and agree on overlaps. The one-step cost bound (3) and the exact index (6) concern particular writings.

## 6. Consequences and limit

For the open row take the computably enumerable family of choices X =β f X with a passing certificate after any change of representative. We may include the presentations of [A133 §3](bare-seed.md#3-a-finite-test-with-changing-arguments) as well, using its own classifier. Curry's and Turing's choices have direct certificates. The construction of [A133 §6](bare-seed.md#6-exactly-two-answers-on-a-family-of-choices) therefore gives exactly two answers **on this family**. It leaves the Curry answer unlisted. By [A139](fixed-traces.md#1-the-result), this itself forces infinitely many actual fixed classes. No progress on exhaustiveness can come from merely adding more open choices while leaving that answer unlisted.

There is a second obstruction to using this decision directly. If an arbitrary operator of finite fixed count has a periodic input taken by some closed observer H to D_L, the same H takes every periodic input to D_L. Use [C013](../research/claims/C013.md) with this observer. The reducts of D_L, all finite prefixes ending in D_L, miss the closed subterm Ω. Thus this particular recognition cannot separate any two periodic classes by a common observer at finite count, even with no restriction on proofs.

The graph and rank tests stop short of deciding D on the unrestricted promise, and a supplied proof need not pass either one. **TLCA 25 is open.** Can a computable distinction on fixed inputs depend essentially on terms that generate all closed subterms, even after passing to other representatives? This would be necessary to avoid the second obstruction in a construction using two distinct observed outputs.
