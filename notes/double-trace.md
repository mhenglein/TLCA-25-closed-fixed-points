# What the second copy tells us in a proof of X X = X

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7737826477) · [Symmetric join](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7737957561) · [Two-copy example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7738270545) · [Hierarchy](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7738424744) · [Review and controls](../reviews/double-trace.md)

All terms are closed unless indicated and all equalities between terms use β alone. A finite exhaustive fixed set would give a partial computable classifier, invariant and total on the fixed inputs, distinguishing every pair of classes. A stronger proposed exclusion is that **no** operator admits a nonconstant classifier on its whole fixed set. Test this at D = λx.x x by trying to recognize the class of I = λv.v.

* A finite certificate for X X = X gives necessary word equations for X = I. Signed integer weights give checkable certificates of a negative answer. They handle some joins where a [previous graph](pointed-decision.md#1-a-graph-of-application-positions) has both a stop and a cycle.
* For any binary application tree of k ≥ 2 copies, **all k copies can be necessary on the given proof** for the nonnegative weight test. Signed weights strictly improve this test, also on a given proof.
* More general equations work for any normal target and also on finite parts of an infinite observation tree. Tree agreement alone forces them. Thus the method cannot separate proposed fixed solutions in the remaining equal-tree case.

These are ordinary arguments. We have neither a decision procedure for every idempotent nor a proof of impossibility of such a decision. D already has infinitely many fixed classes. [TLCA 25](../research/problem.md) stays open.

## 1. Two readings of the same term

Let T(x) be a binary application tree with k ≥ 2 leaves, all x. Suppose T(X) = X. If X has an abstraction reduct λv.M, weak head evaluation of M at fresh v must expose either a binder or v with a list of arguments. Indeed T(X) applies X to at least one argument, and divergence of M would persist after the substitution, contradicting the abstraction reduct of T(X). Thus a bare v decides equality to I in this case.

Take a join. If the path from T(X) fires a tree application, the first such step needs an abstraction from a copy of X. Otherwise each copy reduces separately. By confluence advance the resulting k reducts to one common U. We now have two finite paths

    B from X to U,               A from X to T(U).                         (1)

In the binder case one can of course have (1) as well. We do not infer divergence from the existence of these paths.

Use the [machine](pointed-tests.md#1-the-cost-of-an-observation) and [inverse visit words](diagonal-choices.md#4-from-a-fixedness-proof-to-linear-equations). A word records positions in the starting syntax, counting each dispatch including a bound lookup or display. Each visit to a reduct position expands to a word of source visits. For one contraction use the retained position, prepending the original variable lookup at the root of each substituted copy. At the root of the contractum prepend the application and its binder before everything else. Compose along a path. This reconstruction works across a display followed by descent, keeping the environments and separating segments at the retained displays.

Use B also for its word substitution. Restrict the substitution of A to the ith copy of U to get Lᵢ. Use a for the concatenation of its words at the outside tree applications in preorder. Put a price w on the positions of X and sum over a word to get its price.

**Necessary equations.** Suppose X = I. Write p for the visits of U through its first binder, inclusive. Enter the body with a rigid name. Write q for the visits from there through the bare variable, again inclusive. Count visits of the program, with no extra step for an external name. For two copies, with L = L₁ and R = L₂, we have the following literal word equalities.

    B(p) = a L(p) L(q) R(p),         B(q) = R(q).

Indeed the left U in U U pops the right operand at the same binder that it displayed in isolation. It then follows the same body computation. The visit that would have displayed the name now enters the stored operand by one lookup. This is the last letter of q, not an additional visit. The right U displays and its body supplies the final q. In the general tree visit each outside application once and each copy left to right, traversing p and q at each. This follows by following the pending right children. Every copy except the last starts with a nonempty pending list, consumes the top operand and enters it. The last displays its binder. There are no other consultations of those operands.

Use v for the multiset of visits in p followed by q. On forgetting order the two equations give

    B v = a + ∑ᵢ Lᵢ v.                                                     (2)

Here the maps count multiplicities in their columns. For any **signed integer** prices the following finite test therefore excludes I.

    w a > 0,       w B(u) ≤ ∑ᵢ w Lᵢ(u)    for each position u in U.         (3)

Indeed sum with coefficients v(u) and use (2). Existence of such prices is decidable, for example by rational linear elimination after replacing strict positivity by a lower bound 1. One can multiply a rational solution by a common positive denominator. Equivalently one can just enumerate prices when dovetailing this test with others.

The graph test of [pointed-decision](pointed-decision.md#1-a-graph-of-application-positions) with no reachable stop also yields a nonnegative price on this join using just the first copy. Charge 1 at the reachable application sites and 0 elsewhere. The root of the outside tree has a charged ancestor. No charged application can appear in a deleted prefix on B, since that would be a stop. A retained charged application maps back to a charged site through the first copy by the graph rule. For k > 2 start at all outside applications on the left spine. Thus (3) retains this exclusion without the requirement that every residual be safe on its own.

## 2. An example requiring every copy

Fix the tree T and number its leaves. In the following expressions a list of arguments is in increasing order, all substitutions avoid capture and powers in an argument list mean repetitions.

    D = λr.r r
    M = λd s₁ … sₖ.T with leaf i replaced by d d bᵢ₁ … bᵢₖ
         where bᵢᵢ = sᵢ and bᵢⱼ = I for j ≠ i
    Q = λc.c M,           W(p) = λm.p (m I … I)     with k+1 copies of I
    S = Q W(D)
    X = (λp q.q p (q W(p)) … (q W(p))) D Q         with k fields
    U = M M I … I                                    with k fields.

X takes four head steps to M M S … S. In S we have S →² D (M I … I). The two copies obtained by contracting D each reduce to a tree of identities, then to I. Use the head path through the first exposed I of S. It gives the literal I, because it selects the last identity of an application tree of identities. On B do this in all fields. On A first consume M's k+1 parameters. Then each leaf i has the original S only at field i. Take the same path there. These are paths (1). In particular X is fixed. It is a zero since U unfolds to T(U) by head steps, repeating down the left spine without ever displaying a binder.

**A working price.** Charge just the outermost binder of the M inside Q in X. The exterior a pays once, since the head M consumes the other M. In B each of the two M roots in U pays once. In the leaves of A each corresponding M root pays once per leaf. The root of each normalized field pays twice on B from the two calls of M in S. On A that field gives the same charge in the unique leaf retaining it. To see the charge explicitly, each call M I … I reaches the head of an identity tree after the binders. In the first copy this delivers the second copy to the head, so both visits are grouped into the final root by inverse replay. No other B column pays. Thus (3) holds.

For k = 2 the static graph has just one reachable vertex, with a stop and a self-loop. The vertex comes from the tree application in M. A copy of it fires during the reduction of a field on B, and the same body occurrence in the leftmost M of U returns to it on A.

**No proper subcollection of leaves works with nonnegative prices.** Omit j. We give a multiset z of positions of U such that

    B z ≥ a + ∑_{i≠j} Lᵢ z                                                 (4)

entry by entry. This contradicts (3) with that copy omitted by pricing both sides. Dropping more copies only helps (4). There is no assertion that z is a real machine trace.

Take one visit to each application on the spine of U and the head M binder. Call this part s. Add k−1 visits to the **root of field j**. Here is the accounting for (4).

* B s covers the initial dispatches in a up through the head M binder, including the four-step setup. Remaining exterior demand is at binders and tree sites inside this M.
* Each Lᵢ s uses the applications on the spine of the ith leaf, the lookup of its head d, the right lookup r in D that supplied the recursive M and that M's outer binder. The leaf sites, including the lookup of d, are distinct within M. The other two sites are needed k−1 times each.
* For i ≠ j the added visits on the right are to the literal binder of I in slot (i,j) of M. These positions are pairwise distinct and separate from the leaf spines and tree sites.
* Each extra B visit expands the root of S back to the start of its computation through its final binder, by the chosen head path. It visits the right occurrence of r in D once. The first M I … I uses **every** position in M. After consuming the binders it traverses the entire application tree of identities, including all the variables and all literal identities. Its last identity is applied to the pending second copy. Thus k−1 such visits cover all the remaining demand.

In fact the right occurrence of r in D forces at least k−1 for a witness of this form. B s and a use only the left r, and the omitted field is never retained in any of the remaining leaves.

**Signed prices add power.** Now replace every bᵢᵢ by literal I so that no S is retained. Keep the same paths with no field computations on A. Use any one field k times in place of k−1. The same reasoning gives (4) with *all* leaves included, precluding any nonnegative price. But charge the original M binder as before and charge −2 at the application q W(p) of **each** field in the original X. These sites only contribute to their respective B root columns, once each. They are absent from A, where the uninspected fields disappear. This cancels every excess and leaves the positive price of a unchanged.

These comparisons concern the indicated proofs. The simpler presentation U already unfolds directly.

## 3. General fixedness proofs and normal targets

For the identity target the same test works with a closed context T that has computation of its own. Use any finite paths as in (1), marking the holes even when other subterms literally equal U. Suppose T(I) = I. Run T(I) through the binder and the bare name. Charge the outside visits by their words in A to get a. For each hole i count the times mᵢ its supplied I is entered. Each use consumes both its binder and variable in this full run, including the final use if it displays rather than pops. The same reasoning now gives (2) with mᵢ copies of each Lᵢ.

For example suppose F I = I and F y reaches y with a positive number of arguments, y fresh. On the promise F X = X take a join with X after exposing this open form on the F side. Mark all copies of X supplied for y. If one supplies a binder the first paragraph of §1 again decides the question. Otherwise project the exterior steps back to the open form by replacing the whole residuals by y. Unify all surviving fillings by confluence to get (1), with T(y) an open reduct of F y. The path from X on the other side is advanced at the same positions. This explains why the identity test is available in the presence of arbitrary other arguments. The test may be inconclusive.

**Any closed β-normal target N.** Assume T(N) = N. Number nodes r of N by tree addresses. A node is one binder, with one child, or a variable with its whole list of arguments as children. A segment runs from entry at its address with empty stack to the next display, inclusive, choosing descendants of earlier displays as needed. If X = N, let wᵣ be the visits of U in segment r. Run T(N) through the same tree address, retaining all earlier environments, counting only the indicated segment. Read a word by these rules.

1. Replace each outside visit by its inverse word in A.
2. On entry into a node s of the normal copy at hole i, replace the visit to the binder, or the entire application spine through the variable, by Lᵢ(wₛ).

The result equals B(wᵣ), including the order of positions. Only finitely many addresses are needed. The run of T(N) through the tree can be performed by the machine since it has the given normal form. A certificate for this can be supplied by the path T(N) →* N. Recording multiplicities gives linear constraints on the unknown nonnegative integral counts in the wₛ. Unlike in (2), a visit to one node may demand visits to many other nodes.

**Why blocks can be substituted.** At any entry to an isolated segment in U, change the rigid names supplied for the enclosing binders to arbitrary closures and put arbitrary arguments underneath its stack. The run is unchanged up to the dispatch that displayed the binder or rigid head. All prior pops use frames created within this segment. All prior lookups use internal links, including any aliases for the eventual head. At the last dispatch the binder may now pop, or the variable may follow an external binding. Charge that very dispatch inside the segment. A pop sets up entry to the body with the actual argument supplied in place of the rigid name. A variable gives exactly the pending list of children above the pre-existing stack and goes to the closure for that name, or displays if still rigid. Each child closure keeps its address and environment, even when stored and entered later through another lookup.

Starting at the root, these observations simulate the T(N) computation in T(U), keeping track of the origin of each closure. If the next action is descent at a display, start the corresponding child with the same change of rigid names. This proves the word rule by induction along the finite path. Replay to X by A and separately by B. This argument uses the machine with one visit for each lookup. Resolving aliases for free could remove letters.

## 4. Where the proof stops

In fact the rule only uses **agreement of weak head trees** of X and N. The same simulation works for a nonnormal N on any path ending in a display. In place of a literal node of the normal form, use the whole isolated segment in the corresponding computation of N. Internal lookups, pushes and pops in N are part of this block. Follow the actual environments from the root, tracking the addresses of children through the computation. Every queried successful path uses only finitely many such blocks, although the additional addresses it requires need not close up to a finite system. No assertion about deciding which divergent segments have no display is needed. Here assume T(N) has the same tree as N, as it does if T(N) = N. In fact starting with a successful path in T(N), the simulation with a matching tree for each copy suffices.

If X,N are fixed points of a single F of finite fixed count, their weak head trees already agree by the [finite observation result](pointed-tests.md). In particular each test above from (1) with T an open reduct of F applied to its variable passes at N. The actual words in U work whether or not X = N. Even for T an arbitrary context in (1), simulating both ways gives the same successful paths at T(N) as at T(U). Thus this proposed obstruction, including ordered words and all finite successful queries, cannot separate such a pair. For instance λx.x Ω and λx.x (Ω I) already have the same weak head tree despite the rigid difference in the argument, with Ω = D D.

For D the confirmed yes and no certificates give a partial computable classifier covering at least both the identity and U of §2. One can search across all equivalent writings for the certificates. No assertion of totality on **all** idempotents follows. The stronger unresolved issue for general F is whether a distinction can be forced by actual identity of finite terms inside a divergent computation even when no difference in successful observations is available.
