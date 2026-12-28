# A single missing tagged class forces a closed injection off the list

28 December 2026 · [Question and pivots](absence-plan.md) · [Lean proof](GrantEdge.md) · [Checks and review](../../reviews/commands28/absence.md) · [Replay](absence-replay.md)

Take arbitrary closed data c = (e,s,d,b) in [C021](../../research/claims/C021.md). Write C = λx.L(x) for the actual classifier, where L(x) is the literal abstraction after the first supply. Write Ω = (λx.x x)(λx.x x). Take either

    F = C                    or                    F = λx.Ω (C x).

Take the two **raw** endpoints at each level, e bᵢ and e (d bᵢ), with b₀ = b, bᵢ₊₁ = s bᵢ. No spelling or output of a printer may replace them in the hypotheses below unless the stated comparison is proved. All terms are finite. The only equality of classes is β.

## Result

Section 1 constructs a closed fixed point X(t) for each closed tag t. Neither t nor the data need normalize.

* If even one X(t) is inequivalent to every raw endpoint, there is a **single closed q** such that for every closed x the value q x is fixed, is inequivalent to every raw endpoint, and q x =β q y exactly when x =β y. This gives infinitely many fixed classes outside the entire list.
* Here is a sufficient and necessary condition for that one omission. Call a redex (λv.M) N **charged at t** if some single closing substitution on its free names makes **both** λv.M and N β-equivalent to the half W(t) defined below. Each side may use its own β proof, with the same substitution. A term y has a free comparison at t if y →* T ←* F y with no charged step on the left. Ordinary single steps suffice. The right reduction is unrestricted.

    For every literal raw endpoint y with y =β X(t), y has a free comparison at t.   (1)

Condition (1) holds **if and only if** there is no such endpoint. In fact (1) excludes a free comparison on **any spelling** of X(t). The obligation in (1) concerns just the raw endpoints in that one class. No effectiveness, uniform bound or information about the other classes is assumed.

In particular, if the total fixed count is finite, then **for each closed t** some literal endpoint y =β X(t) exists such that **every** fixedness diagram on y has a charged step on its left. This need not be a literal copy of W(t) W(t). For different tags the resulting y need not differ. One cannot infer a single step common to all diagrams. The quantifiers matter even for a singleton.

The positive test in this proof searches for a raw endpoint meeting a given tag class. It never has to decide freedom. The [Lean input](GrantEdge.md) constructs this search and proves the two alternatives for the stated literal terms. In particular there is no assumed worker, computable guard, normalizer or projection beyond the two concrete heads and their definitions. The abstract Frame interface used inside the proof has no justification here for arbitrary F. [TLCA 25](../../research/problem.md) stays open.

## 1. Planting a closed tag

Use the [normal syntax code and readback](price.md#3-generating-actual-syntax) of Meter28.Deliver. Put box(z) = λa b.z with both binders unused. Let S on six arguments select the third. Set D = box(tr(encode F)), A = box(ar), B = box(br). Define

    W(t) = λx.x S box(t) D A B (x x)
    X(t) = W(t) W(t)
    G(v,t) = v S box(t) D A B.

The code of F is normal even when F has no head normal form. All the displayed pieces of W(t) other than t are normal. In particular W(t) can reduce only to W(t′) with t →* t′. A common reduct and injectivity of the displayed syntax show W(t) =β W(u) exactly when t =β u. This is a reflection statement, with no claim of an executable decoder for t.

For independently changed tags m,n the first supply gives

    W(m) W(n) → G(W(n),m) X(n).

The operator G(W(n),m) reduces to F using only operands that start with two lambdas. Indeed W(n) S produces

    S S box(n) D A B (S S).

First reduce the final S S once to an abstraction with at least two binders. Now select D. Supply box(m) and D, then the two handlers. This uses precisely the verified syntax decoder. The recursive argument has been left intact. Thus X(t) →* F X(t). A simultaneous step at the supply can advance each tag first. The recursive call then uses the actual changed **right** tag twice. This tag may differ from both the original and the one on the left.

## 2. A directed comparison for a single t

For this section fix t and the protected half W(t). Write Dₖ(u,v) for a join with k paid parallel rounds on the left, any finite number of free parallel rounds anywhere on the left, and unrestricted reduction on the right. Idle paid rounds allow padding. A free parallel round may contract any set allowed by the usual parallel β rule provided each selected redex is uncharged before the round. The same test applies recursively under binders.

This definition at k = 0 agrees with the ordinary step version above. A single uncharged step is such a round. Conversely sequentialize a free parallel derivation by doing child reductions first, then the selected root. If the reduced children could be made the protected pair, the original ones could as well by the same closing substitution. This is impossible at a free root. A root before any child reductions would also preserve eligibility of the relevant copied redexes by substitution. No oracle evaluating an uncharged predicate is required.

The gate survives renaming and substitution because a closing instance of the image composes to a closing instance of the source. It survives reduction by transitivity of β. These are Gate.rename, Gate.subst and Gate.keep. A mixed residual square with an ordinary parallel step therefore preserves the flag. In particular

* Dₖ(u,v) and u →* u′ imply Dₖ(u′,v),
* Dₖ(u,v) and Dₗ(v,w) imply Dₖ₊ₗ(u,w).

The [C025](../../research/claims/C025.md) projection must preserve the very same cost. The proof redoes the weak head factorization with this binary condition. Postponing a free inner step through a substitution uses the same flag in every copy. Following the old input through the list and any suspended binders now gives

    Dₖ(L(x),L(y))  implies  Dₖ(x,z) for z literally y or a raw endpoint.       (2)

The proof descends on the actual common term. It neither charges a chain of class equalities as one comparison nor assumes that the other side has bounded length.

All decoder contractions of §1 are free. A double-binder operand cannot become the one-binder W(t) by any substitution and β-conversion, by confluence and the exact description of reducts of W(t). If u ≠β t, the closed operands W(u) do not belong to the protected class either. Hence X(u) reaches F X(u) for free. This works even if u has no normal form.

## 3. Checking the two heads

Call.Frame requires two facts. First, no reduct of F y can be literally W(m) W(n), for any y,m,n. Second, Dₖ(F x,F y) projects to Dₖ(x,z) with z as in (2).

For C the pending operator keeps two binders. After supply the output keeps its outer binder. This rules out the stated early stop. Advance the left input to L(x) at the same comparison budget. The common abstraction forces exposure of L(y) on the right. Use (2).

For the second head, while supply is pending the operator body is an application of Ω to an argument, a shape different from the body of W(m). Every reduct of Ω is literally Ω. After supply the outer application has operator Ω and thus differs from W(m) W(n). For projection advance the left input to Ω (C x). The common operator forces exposure on the right. Remove the Ω applications retaining the same cost on their arguments, then use the first case. See Call.plain and Call.rigid.

## 4. Paying once and following the actual descendant

Suppose (1), and suppose some y =β X(t) has a free comparison. Minimize k over all terms y with a free comparison and all u =β t for which Dₖ(X(u),y). This set is nonempty by confluence. Compose to get Dₖ(X(u),F y). The early stop exclusion forces the two halves to be supplied at some time. Immediately before the first supply they are W(m),W(n) at tags both β-equivalent to t. Their contraction costs a paid round. It may also reduce their tags. By §1 and left advancement we obtain

    Dᵣ(F X(w),F y)     for r < k and w =β t.

Here w is the actual new recursive tag. The stripping lemma Call.peel is insensitive to the number of earlier free steps or the amount of work done to either tag.

Project to Dᵣ(X(w),z). If z is y it already has a free comparison. Otherwise it is a raw endpoint, and soundness gives z =β X(w) =β X(t). Now (1) provides the required free comparison. Both cases contradict minimality.

It follows that (1) precludes **all** free spellings in the class. In particular (1) rules out any raw representative. Conversely omission makes (1) vacuous. Also if t is omitted and X(t) =β X(u), then t =β u, since otherwise X(u) has the free comparison of §2. See localIff, hard and distinct.

## 5. Turning one omission into a closed map

Let Hit(t) say that X(t) is β-equal to some literal endpoint. This is saturated in t and searchable. Construct the syntax of X(t) by inserting the supplied closed syntax in the two holes under the binders. A witness supplies a level, a side and a finite β-comparison. In the [Lean proof](GrantEdge.md), hitSearch uses the verified endpoint syntax operations and Histories.comparison on finite trees. There is no search for absence.

Suppose Hit misses t. The predicate on g saying that some closed x has Hit(g x) is itself searchable. It suffices to try Interpret.term d over finite trees d by coverage modulo β and saturation. This predicate misses the entire class of λx.t. The [zero lemma](../../formal/FrontierResearch/ZeroReturn/Search.lean) supplies a closed g with no abstraction reduct such that Hit(g x) fails for **all** closed x. This single use of the zero lemma avoids a choice of a new source for each label.

Literal insertion is programmable here. The term factory F takes the tag and supplies it to the displayed binder template with the code of F already present. Let q be the closed program λx.(factory F (g x)) (factory F (g x)), with parentheses indicating that each factory argument uses the same tag. Then q x →* X(g x). It is fixed and avoids every raw class. If q x =β q y then distinct gives g x =β g y. Since g has no abstraction reduct, the last arguments must meet, so x =β y. The converse follows by congruence. Applying q to the pairwise distinct normal witnesses of the library already gives countably infinitely many solutions.

The conclusion gives a closed map. It asserts neither an inverse nor a uniform selection of g without the miss. Call.off checks the existential map. Call.required and Call.triggers give the finite necessities. For triggers, if an endpoint freely reduces to a spelling with a free comparison then it itself has one. On the right simply reduce under F.

## 6. Freedom cannot itself be searched exactly

Even the test on the tag u alone for whether the root of X(u) is free at t is not searchable. It is precisely u ≠β t by Call.exactAllow. If this complement admitted a positive search, it would be a saturated searchable predicate missing t. By the same zero construction some g without an abstraction reduct would satisfy g x =β t on **all** closed x. The last arguments would then all be equal. Two normal witnesses suffice for a contradiction. Call.noExactRule checks this with the finite-tree definition of search. For ordinary computable enumerability, a hypothetical enumeration of the complement together with enumeration of β-equality to t would decide equality to that fixed t. Given a machine, effectively make a closed waiting term g which reduces to λx.t on halting and has no abstraction reduct otherwise, by the usual step simulation. In the first case g sends both normal witnesses to t. In the second it cannot send both to t by last-argument cancellation. The alleged decision procedure would decide halting.

For the closed embedding q of §5, **every** spelling of q x lacks a free comparison at the corresponding tag g x. This is Call.offStrong. Each x has its own protected pair. It does not assert that a single gate charges the whole range.

## 7. What this rules out

A program cannot keep a finite total by printing all other fixedness proofs against a default while every raw representative of the protected class would first deliver freely and supply a free-left proof. This includes any effective sufficient rule for freedom if the transfers really hold for the same t and the literal raw endpoints. The gate can be enlarged to the semantic one in the proof, with no computation of its negative test.

The result gives no contradiction just from a finite number of hard raw spellings, and no assertion that hard spellings at different tags occupy different levels. In the [next test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8155044644) we ask whether one can confine those spellings to an initial segment. The [separate copying obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8154696408) concerns the simultaneous exact residuals of single steps on another installation. Its test and the present hypothetical closing substitution have different meanings.
