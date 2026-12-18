# How far can one reduction hide a protected call?

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7845732972) · [Bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7845913857) · [Review and replay](../reviews/terminal-forks.md)

Work in finite untyped λ-calculus with pure β, allowing reduction under binders. Use the [tagged candidate](meeting-prefix.md#1-a-tag-with-a-known-origin), including its choice of protected call P. A display at depth d is a reduction to d nested finished fields following one wrapper in each and ending at literal P. Other positions need no normalization. Let δ be the least display depth, with ∞ if absent. Count variables, applications and binders once each in |Z|.

**Endpoint bound.** For any W →* Z,

    δ(W) ≤ δ(Z) ≤ δ(W) + |Z| + 4.                                        (1)

In particular if a common source reduces to P and to Z, then Z has a display of depth at most |Z|+4. The source and the number of contractions can be arbitrarily large. No fixedness proof, negative certificate or separation assumption is required. One can replace |Z| by a count of positions with a nonempty history on W →* Z.

The [ordinary parallel estimate](meeting-prefix.md#4-the-first-exit-of-an-approved-input) charges the path. Here the extra openings are paid for by distinct **positions in the target**, with four exceptions. The distinction between a common source and a common reduct matters. We will use residuals of individual contractions, including different copies of a duplicated one, without passing to a price common to an entire family.

This is an ordinary proof. The [upper bound of two classes](meeting-prefix.md) still needs separation to yield an example. [TLCA 25](../research/problem.md) remains **open**.

## 1. What can already be in the target?

Give every syntax node a history, a finite word of brackets A[h], where h is another such word, starting from the empty word. Concatenation is juxtaposition. At a redex with application history a and binder history b,

* prefix v A[b] to the root of each inserted copy, using the replaced variable's history v,
* prefix a to the result root.

If both prefixes land at that root the second is outermost. The binder itself supplies no other letters. Inside each copy the histories are unchanged. A whole word can be followed as a factor even when the variable bearing it is replaced. This is the projection retaining A alone of the [ordered histories](ordered-origins.md#1-two-projections-of-histories).

Suppose we have two finite paths W →* V, W →* Z. Form the usual residual rectangle, completing individual steps or parallel developments across each other.

    W  ———→  V
    ↓        ↓
    Z  ———→  U

**Claim.** Any bracket at U made on the right edge V →* U came along the bottom edge from a bracket position already at Z. If it is at top level in a word at U it was at top level at Z. The entire top-level word at its Z site occurs contiguously around it, with its original order and contents. This last conclusion persists through further common steps **for surviving occurrences still at top level**.

Here is a proof to specify the rectangle and the tracking. In one elementary square choose two subsets of the redexes already there, working inside first. After either choice develop the residuals of the other set. Temporarily colour every bracket occurrence in the initial histories distinctly, including nested ones. Give a fresh colour to each redex occurrence in the union of the two subsets. The A brackets it supplies, also in a residual step, receive that colour. Copies retain colours. This convention is local to the square.

The two results including colours agree. This is the complete development calculation. Inside an abstraction recurse. In an application with no head contraction recurse on the parts. If the root is used on at least one path, the final result is obtained by developing the two inner parts, then substituting with the indicated prefixes using the original application and binder. To commute an inner step past the substitution, a prefix on its application moves to the result root unchanged. Substituting into the binder body does not change its binder word. At the variables of that body, simultaneous substitution with fresh binders gives the same inserted copies with the same prefixes in order. This proves the calculation also for nested steps and for duplication before an inner step. Equivalently, the substitution proof for parallel reduction works with a prescribed colour at each developed redex. If the root was on both paths there is no further contraction of that root on either outgoing edge.

Thus a newly supplied bracket on the right vertical edge of one square was supplied on the left vertical edge and inherited across the bottom. A bracket inherited down the right from an occurrence inherited across the top has that **same** top-left predecessor via the other route. This follows from the distinct local colours. It includes a bracket copied inside a new bracket.

At each vertex mark brackets supplied since the top of its column, including their surviving copies. By induction down the rows every mark at the right of a horizontal edge is inherited from a mark at the left. The assertion is vacuous on the top row. In a square a new bracket on the right was just treated. An inherited mark there traces across the top to a marked position at the top left by induction, so the second colour calculation applies. Iterating along the bottom proves the claim. Inheritance cannot lower nesting depth and never splits a word.

A colour attached once and for all to an entire family would cause problems. For example, with variables g,h start at

    (λy.h y y) ((λx.g x x) R)

with R a redex. Duplicate inside first and contract the first R, or duplicate outside first and contract R in the first copy of the argument. In the four positions obtained by both duplications these choices select a column and a row. The shared corner is consumed, but both outgoing sides can still contract R at different corners. The claim concerns positions in the final histories.

## 2. Finishing without opening the next call

Recall the syntax, using fresh binders, Church application trees and the [forward bracket compiler](../formal/FrontierResearch/Generator.lean).

    I = λu.u                J = λu v.u v
    K = λu v.u              C = λu v w.u w (v w)
    D = λr q.q J I I I (q J C K I r (r r q))                 P = D D Q

Q is the normal four-operator tree for (C I I I (K I I)) R, where R is the S,K,I compilation using C for S of λe x.Bₑ[x]. Here Bₑ[x] = λa.a e (H(t₀,x,G(t₀))) with the installed generators of [Meeting prefix](meeting-prefix.md#1-a-tag-with-a-known-origin). Write B = B_D. We use that one prescribed opening of P yields B[P] by the two traversals and forward decoding under binders. In the second traversal first obtain the literal λe x.Bₑ[x], then supply D and the recursive argument. The tag e and the old x occur just once. A finished field retains the tag and each old wrapper in all later finished extensions.

In the rectangle take V to be a displayed term at depth d. Mark just the inner D D in its literal terminal. Keep both halves with all their histories. At a contraction of this marked application record an activation and mark the recursive D D in the result. In particular it is marked under the waiting q even if q has yet to be supplied. A marked application has closed normal halves. Treat it as a constant with this one additional rewrite, doing the actual β step, with all history data. Other steps are ordinary β and may copy or discard a whole mark. An unrelated subterm with the same spelling is left alone.

We continue U to a display at depth d+n. We require the particular A bracket supplied at each of the n new tags by its activation to have been made on V →* U. It is essential that none of these brackets be made for the first time in the continuation out of U.

First finish the old exterior. The marked terminal was in a permanent wrapper, unless d = 0, and exterior completions need no work inside that operand. Thus we only have to consider a right-edge reduction from a literal P. If no activation occurred this call is unchanged, since the only redex was the marked one. Otherwise the first step is forced.

Project the prescribed decoding after this step across the rest of the reduction. The decoding uses only ordinary steps. In the resulting rectangle its residuals still use no marked step. The opposite projection can copy or erase activations but cannot increase the maximum generation activated. This can be checked square by square. Contractions within a mark are impossible before activation, and the newly created recursive redex is never a residual of an old step. Contracting around an unactivated mark passes it whole. Decorate each activation on the given path with a distinct token on its supplied brackets. Copy this token to the residuals. The coloured square calculation of §1 gives the same decorations at the meeting point. In particular it works for the right half which was the operand of the activation.

From the prescribed side the path starts at B[P], with only the new inner self-application marked. The D in tag position is bare, normal and cannot change under the free a. All remaining marks stay in the unique old wrapper. Finish the exterior and recurse on its operand, decreasing the available generation bound by one. This terminates even if many discarded copies were worked on. The path out of U used no activation. Thus each chosen tag's particular bracket was present at U, and it is at top level both there and at the finished tag. By §1 it belongs to a whole word inherited from a node of Z.

## 3. Reading the tags

Read the histories on the prescribed side of the squares of §2. The untouched recursive call inside each prescribed opening has its own histories. Work on later generations or in other positions does not touch an exposed tag. No restriction is needed on the initial histories at P.

Index the activations by i = 0,…,n−1. Write bᵢ,rᵢ for the outer binder words of the left and right D at the i-th opening. The three occurrences of r in the left D give the tag, the next operator and the next operand respectively. From i = 1 on their words w,u,v are fixed. Both D bodies are now copies of the original right body and only their outer roots have received prefixes. Hence

    bᵢ₊₁ = u A[bᵢ] rᵢ                 rᵢ₊₁ = v A[bᵢ] rᵢ
    tagᵢ = Hᵢ w A[bᵢ] rᵢ.                                                (2)

The displayed A[bᵢ] in the tag is precisely the bracket of §2. The possibly varying prefix Hᵢ includes the transfer into the e position. The recursive argument is supplied as a whole. Added prefixes there land on the application to Q, leaving both internal binder words unchanged.

The height of an empty word is zero. A bracket has height one plus the height of its contents. Take maximum for a word. Its **profile** lists the heights of all its top-level brackets, in order.

**Prefix fact.** The profile of Hᵢ w is constant for i ≥ 3. To see this, let cᵢ be the history at the inner D D application and l the history on the λq in the left D. The word l is fixed from i = 1. The word cᵢ is fixed from i = 2, since the recursive r r application itself is the same interior site, and the whole argument is r r q. Write qᵢ for the root word of the supplied Q. The q binder has word cᵢ l on supply, so

    qᵢ₊₁ = ξ A[cᵢ l] qᵢ

with ξ fixed from i = 1. The two traversal operands Q have words of the form η A[cᵢ l] qᵢ with η fixed from i = 1. Their heights are therefore constant from i = 3. Every interior history of Q is unchanged.

For clarity, in the two traversals take the outer heads of Q before any internal contractions. Each varying Q word is then used only **inside** an A bracket at a variable supply. Its height suffices to compute the profile of that bracket. After supplying q the history at the root application of the whole call may depend on the previous stage. A prefix on that root passes only to the root of the result, never to the proper tag position. Before applying the second traversal to its two arguments one may keep them as fresh variables. The remaining syntax and histories from the left body and the trees are fixed, apart from the bracketed contributions just described. The prescribed steps are identical and compute profiles by concatenation and maximum followed by increment at A. Thus also the word at the restored variable e and the contribution of its binder on supply have fixed profiles. This proves the fact without requiring equality of the actual words or constancy of the top-level length of qᵢ.

## 4. Charging different tags

Let Mᵢ = A[bᵢ]. Their heights strictly increase. For i ≥ 3 the height of Mᵢ is greater than the height of rᵢ. In fact bᵢ contains Mᵢ₋₁ and rᵢ₋₁, which already contains v. This accounts for every part of rᵢ = v Mᵢ₋₁ rᵢ₋₁. Thus in tagᵢ no marker Mⱼ with j ≥ i can follow the distinguished Mᵢ.

For each i ≥ 3 take a site of Z supplying a whole contiguous word containing the distinguished Mᵢ, as in §§1–2. Suppose the same site serves i and j with i < j. In the common word Mⱼ must lie to the left of Mᵢ. Indeed if the position used at j were to the right of the position used at i, this would contradict the preceding height bound in tagᵢ. Read now at j. To the right of the distinguished Mⱼ we have exactly

    rⱼ = v Mⱼ₋₁ v Mⱼ₋₂ … v Mᵢ rᵢ.

The Mᵢ position must be the indicated one. All intervening v words and rᵢ have smaller height, and the other displayed markers have larger height. Consequently on reading at i, the prefix Hᵢ w must end in Mᵢ₊₁ v. This holds also for j = i+1.

The position immediately before that suffix v has a fixed height by the prefix fact. So there is at most **one** possible smaller index i in any reuse, across all sites. Discard it if present and discard the first three indices. The remaining sites are distinct.

In fact let s be the number of sites at Z with nonempty history on the left edge starting with empty histories. We have proved

    n ≤ s + 4,                 and n = 0 if s = 0.                        (3)

Thus Z displays P at depth d+n ≤ d+|Z|+4. The other inequality in (1) follows by prepending the given path. Taking V to be any minimum display proves (1) when finite. The infinite case follows from that same prepending argument.


## 5. The alternative actually reached at a first disagreement

Here is an application to the [negative trial and threshold](meeting-prefix.md#4-the-first-exit-of-an-approved-input). Take padding N at least the number of parallel rounds of the given b, in addition to its earlier requirements. This is a computable change that retains coverage. Assume a merger and take any minimizing instruction x. Write

    d = δ(x),                 L = N+d,                 h = min δ(raw).

We have h ≥ N+d+5. By the [shared-prefix estimate for two routes](release-balance.md#2-what-happens-after-a-shared-prefix), the first disagreement of a shortest display with the repeated choice α occurs after k < d choices. Its hypotheses hold since h exceeds the cost of b by more than three. Continue the display by the canonical route at P as usual.

Prescribe any comparison along α for k+1 levels obtained from a and the [repeated squares](meeting-prefix.md#2-finite-data-and-repeated-choices). Thus start with a ending in E[U], then at U use p₀, then p₁, and so on. At the last field every alternative already present comes by reduction from a raw print. This follows for E by the actual right arm from B[x]. In a repeated square it follows by completing from E, since all old alternatives survive and the others are additions. Use these very paths, with additive transport for the route. No bound is imposed on their lengths.

**Necessary size.** In the last prescribed field there must be a payload Z, already present and different in position from the designated one, with

    N + k + 2 ≤ s ≤ |Z|.                                                  (4)

Here s can count just the nonempty histories on one path from the early payload of that alternative to Z, starting empty **there**. In particular a bound |Z| ≤ k+C for *every* alternative at that field would contradict N+2 > C. No price for other alternatives, indices or fields is needed.

To prove this, follow the k shared choices by [early descent](meeting-prefix.md#2-finite-data-and-repeated-choices). The last early input now reduces to the last prescribed field, and has a display of depth d−k choosing differently. Factor the prescription once more to the [early stops for all wrappers](nested-cuts.md#4-all-earlier-operands-at-once). Mark all those wrappers individually. As in the two-route estimate, compare first in an additively labelled completion. The competing wrapper cannot carry the designated mark. In particular it cannot have carried that mark at its own finished stop. Each prescribed wrapper moves whole and once. A mark in a payload is not a mark on its wrapper.

Now use the ordinary single-field normalization projection at these stops, retaining the marks. If the competing wrapper is unmarked, a fresh print has a display of depth at most d−k+2, contradicting the lower bound on h. Otherwise its mark is that of an alternative. The old case of the early-stop argument gives a display of depth d−k−1 from its early payload W. The prescription gives W →* Z. These steps use the zero-loss conclusion only in the marked case. They require no identification of unlabelled paths with the same endpoints.

As Z is a reduct of a raw print, (1) and (3) give

    N + d + 5 ≤ h ≤ δ(Z) ≤ d − k − 1 + s + 4.

This proves (4). In contrast to a bound on the full reduct after all k+1 comparisons, even a very long row of small alternatives cannot pay for the extra openings by sharing the cost.

## 6. Testing a reset

The desired next move would be to replace Z by the original print, or some short reduct of it, while keeping the fork from W. This is where a common reduct would be insufficient. The supplied path **ends** at Z from the print side. It need not go through the print on the W side.

The [late split with one unfiltered seed](meeting-prefix.md#5-a-late-split-with-just-one-unfiltered-seed) tests this. Use its exact notation, choosing n after all the local bounds, including the size of Y(z). Its negative trial at x = T(z) has d = n+21 and first disagreement after k = n. The explicit comparisons take the first field at x and n more starting at U = T(w). At the early stops from x the alternative is Y(J₀²ⁿ(z)), with a display of depth 20. This reduces to the single alternative of the last completed field,

    Z = Y(W₂ₙ).

Indeed pᵢ starts at T(W₂ᵢ₊₂) and exposes Y(W₂ᵢ₊₂), so the last p is pₙ₋₁. Its stream stores all 2n entries up to B²ⁿ⁻¹[P] separately and a call on B²ⁿ[P]. The entries alone contain at least n(2n−1) field binders. Thus linear growth of the lower bound in (4) creates no size contradiction. The test uses an arbitrarily large n with the seed's stream code fixed before n is computed.

More sharply, no early alternative with a display of depth at most 20 can reduce to Y(z) itself for sufficiently large n. Otherwise (1) would give δ(Y(z)) ≤ 24 + |Y(z)|. But the seed raw reduces to Y(z), so δ(Y(z)) ≥ h ≥ N₁+n+26. Here N₁ is the padding of the negative trial. The common source property at the short expression is genuinely false in this control. It holds at the large one by §5.

The test still uses an **unfiltered** seed. The endpoint bound does not show whether a schedule in which *every* seed passes the negative test can supply the growing alternatives. The open question for this method is whether all large alternatives needed by a merger can be generated by authorized trials alone.
