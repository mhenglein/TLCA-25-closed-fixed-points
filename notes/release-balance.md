# What a fixedness proof pays at all later slots

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7842346547) · [Isolation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7842642467) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7842765168) · [Checks](../reviews/release-balance.md)

The [tagged one-list candidate](meeting-prefix.md) has at most two closed fixed classes. A trial prints a fixed input against a default to identify them. Its negative certificate concerns **one** repeated choice of slot. The hard case for separation is a path to the protected call that leaves that repetition.

* On the original schedule a competing path that follows a display past its terminal pays almost the entire minimum raw depth again. This gives a strict bound on the first disagreement (§2). If the targets merge, one can pass from trial to trial **infinitely often**. Each decoded trial costs at least one unit at an interior vertex of an actual normal tag. We locate the compensating increases in the supplied proofs (§3).
* A finite system of inequalities on node weights prevents these increases. With the decoding of §4 this suffices for separation, even allowing arbitrarily long runs of old choices.
* **Every list satisfying that rule has countably infinitely many closed fixed classes.** Only the existing back generator is needed. At a fixed depth, later children of a field cost arbitrarily much. After enough recursive calls we can make an arbitrarily long initial segment of them cheap. For different speeds this forces inequivalence (§§5–6). The proof allows any choice of certificate or representative for a release.

All terms are finite and untyped. Equality is pure β up to renaming, with no restriction to normalizing terms. These are ordinary proofs using the earlier forest and transport results. The unrestricted [spectrum](../research/problem.md) and the separation question **without** the inequalities are open.

## 1. The terms and the paths

Use the [tagged templates](meeting-prefix.md#1-a-tag-with-a-known-origin) with their literal normal generators. Recall the following expressions at free p,q and local field name a. Write I for identity.

    t₀ = λh.h I                 s(t) = λh.t h I
    G(t) = q p q a t            H(t,u,v) = p p q a t (a u) v
    B[x] = λa.a D (H(t₀,x,G(t₀)))
    f = λp q a t w v.p p q a t (a V(t)) ((p p q a (s(t)) w (G(s(t)))) v)
    g = λp q a t.H(s(t),U₀(t),G(s(t))) G(t).

Install p=f and q=g. The operator is F=λx.B[x]. The normal tag D is λr q.q J I I I (q J C K I r (r r q)), where J=λu v.u v, C=λu v w.u w (v w), K=λu v.u. The targets are S=A A I with A=λl v.B[l l v], and P=D D Q with the normal two-pass code Q from the cited construction. Both expose B on themselves. In the prescribed opening of P, the new tag and both new halves come from the operand D.

A finished field is the outer binder with its rigid head and tag and a finished stage H. Its tail consists of zero or more child stages applied successively on the right spine, ending in G. Children have the next index. A front step in blocks of six replaces the original wrapper a u by a front print and puts a u in a new first child. A back step in blocks of four at G appends a child with a back print. Every old wrapper persists once. A raw print means the corresponding V or U₀ with actual installed arguments, before executing the program. Reset at the index actually used by the block, which may be a partly normalized iterated successor. Old payloads reduce independently. We use [the finished-target and cofinality arguments](nested-cuts.md#1-the-list-and-the-new-terminal) including at open payloads.

Use [labelled routes](key-feedback.md#4-routes-under-a-directed-bound). A finite route chooses a wrapper in each successive finished field, continuing in its payload with surrounding names free. From the same spelling, two routes agree if these choices coincide in a common additively labelled completion. An infinite route specifies compatible finite routes of all lengths. At a contraction add the variable weight to each inserted root and the application and binder weights plus one to the result root. The common endpoint property is independent of the initial weights. Agreement and disagreement persist, by projecting back the surviving head of each wrapper. Transport along a **specified** reduction is bijective and preserves all common prefix lengths. Its inverse prepends the reduction. This also gives transport over any specified finite β zigzag. Different zigzags can induce different maps.

Write E(X) for the set of routes given by a finite display from X ending at literal P, continued by the prescribed old choices of P. Let d(r) be the least depth of such a display for r at the current spelling. Transport takes E bijectively to E. In the forward direction use residual squares and finish the old choices. An opening in a parallel round at P costs at most one further choice. This follows by the [marked opening argument](meeting-prefix.md#3-proof-of-the-prefix-bound), since the next D D is new. Prepending costs nothing.

A fixedness certificate at x has actual paths

    a₁ : x →* T[U] ←* B[x],              b₁ : x →* U,

where T is a finished field and b₁ is the restriction on the original input of the right arm. The other payloads are reducts of raw prints. The map L on routes at x transports along b₁, inserts the designated choice in T and transports back along a₁. It adds one to the length of any finite common prefix. There is a unique route α fixed by L, obtained by finite iteration at every depth. By [Meeting prefix §§2–3](meeting-prefix.md#2-finite-data-and-repeated-choices), the negative certificate ensures α is outside E(x), **before** separation. This is the only consequence of the negative walk needed here.

## 2. What happens after a shared prefix?

In this section use the original padding and normal code. Let h be the minimum display depth on raw prints, or ∞ for none. We have h≥15 by [the threshold estimate](meeting-prefix.md#4-the-first-exit-of-an-approved-input).

Suppose r,s in E(X) first disagree after k choices. If d(r)≤k, then

    d(s) ≥ k+1+h−3.                                                    (1)

Take the r display with canonical continuations through k+1. The last field is a **single-slot** B[P]. Extend the s display canonically as needed to length e=max(d(s),k+1). At each of the k shared choices use the [zero-loss early descent](meeting-prefix.md#2-finite-data-and-repeated-choices). Both displays pass through the indicated early payload with the residual agreement retained. Thus we have a prescription reaching B[P] and a competing display of length e−k choosing a different first wrapper.

Mark the application of the sole prescribed wrapper at its early stop. First compare in a labelled completion with the extra mark, which travels whole. The competing selection is unmarked there by disagreement, hence already unmarked at its display. Now use the ordinary [box projection at a single field](nested-cuts.md#4-all-earlier-operands-at-once) carrying that mark. Only the old marked wrapper is available in the prescribed finished field. The competing unmarked wrapper must therefore come from a new print. The normalization allowance gives h≤e−k+2. In particular e=k+1 is impossible. This proves (1) even at k=0 and avoids any assumption that all routes reaching P agree.

For a negative certificate write B₁ for the parallel length of b₁. If r in E(x) first differs from α after k choices, then r and Lr first differ there too and d(Lr)≤d(r)+B₁+1. Hence

    h > B₁+3   implies   k < d(r).                                     (2)

This follows from (1) applied to r,Lr. It holds for **every** display, including at depth above h. It improves the earlier slope where the cost condition holds, for example at a minimizing trial with padding covering B₁. The depth d(r) can still be arbitrarily large.

## 3. An interior tag and the cost of repeated exits

At field n≥0 of a route observe the weight of the **first r in r r** in the normal tag D. This vertex stays put. The entire tag is under a rigid variable head, and motion of earlier wrappers cannot change that interior vertex. Thus its weight is well defined by transport and labelled confluence. Write p for the lower limit of these weights as n tends to infinity. It is a natural number or ∞. Dropping any finite prefix and inheriting the weights gives the same p. On E it is finite, since from the displayed P every sufficiently late tag copies the very same interior of its original right D. Substitution charges at the root of D do not change its interior.

The weight of every surviving vertex is a nonnegative integer affine function of the initial weights. Its linear part contains at least one initial vertex, by the substitution rule. Thus an entrywise increase by at least one adds at least one to every reading. We use the following further property of the original decoder. If in a term we increase by at least one the weight at the **immediate operator child of every application**, and leave all weights at least as large, the property persists after any common reduction. A retained application keeps that child or receives a substitution there with its variable prefix. A contraction at the child retains its root weight on the result. Applications copied wholly inside a substitution retain the property. These cases also cover a new redex formed by substitution, since the application node already existed.

For the original raw block use ten literal fields, then M(t) I. Its operator reduces to λi.Ŷ, encoding Y=Bᴺ[xⱼ] with every application u v translated as i û v̂. In the indicated decoding, after supplying I and contracting every inserted I û, the resulting Y has gained at least one at every operator child over a zero start on Y. This includes applications under binders. The property just proved reaches the tag reading. Thus **resetting to zero at Y costs at least one unit of p**. Only an actual decoding on the selected route is charged.

Here is a precise account under a merger. Start on S with a route in E(S), which exists by a finite comparison with P. Use zero initial weights at each new input. At an approved input x, transport along a₁. If the selected wrapper is the designated one, continue in U and prepend b₁, back at x. Any other wrapper in T has an actual path from a raw print by the right arm. Prepend it. A fresh selection also has a raw path, using the additional expansions from T. At S use its literal opening with the same old and fresh alternatives. At literal B layers use the old choice or enter a new raw print. All these operations preserve having a display on the remaining route, by persistence, transport, restriction and prepending. In particular at a finished binder a display cannot stop before making a choice.

Record the **signed change** in p on a selected payload using the inherited weights on the forward path and those induced by the prepended path from its reset source. A positive change is possible at a designated U or at an already present auxiliary slot. It is the difference of the two eventual readings of the *same* route at that payload. At a fresh choice we can reset the raw weights to zero for free, by factoring to complete blocks with inherited nonnegative weights. There is no positive charge at a literal old B step or the old step of S. When the route enters a decoder, project it along the actual decoding, then reset as above.

Every such itinerary has infinitely many decodings. Otherwise after the last one it could eventually follow only designated moves at some input. This would be α in E, or the old S route in E. The latter is impossible since at every depth S can make the two steps to B[S] and expose its old input without ever hitting P. More explicitly a display from S must take those two steps by weak head factorization, since I cannot give Q. If the first selection is old, the remaining display comes from S with one fewer level. The same one-level decrease holds for an exit to a print from S or a literal B layer, by factoring the display and prepending the actual generation of its chosen slot. Thus even returning to raw initial layers infinitely often without decoding is impossible. In an individual negative row, infinitely many uninterrupted old moves are excluded by α outside E.

Consequently through t decodings, the sum of the positive changes at comparisons is at least t−p₀, where p₀ is the initial value. In particular **infinitely many actual transfers increase the eventual reading**. Bounding the number of positions whose values ever change, or testing just the initial split, does not give this account. On the other hand nothing here bounds that sum above. This is a necessary condition on a merger, not its exclusion.

## 4. A finite condition that pays for every exit

Now use a different schedule with the **same** f,g templates, allowing the normal prints to change. Use a default S and approvals of closed fixed x via the following finite data.

* Supply the certificate of §1, including for each other payload V a path from its actual raw print to V. If seeking separation of P, require the negative certificate on these very paths a₁,b₁ with this indicated U. The infinitude result below does not require negativity.
* Give x positive integer node weights w. At U require the weights induced by a₁ from w to dominate those induced by b₁ from w, entry by entry. At each V require the corresponding weights from a₁ to dominate those of its supplied path from the raw print at zero. These are finite affine inequalities. The old comparison for S with all weights one needs no special instruction. It uses A A I →² B[S] with an empty right path.

Use back prints of S, and front prints of approved x or S. Print M(t) I directly with M(t)=t I T p q t as in [Nested cuts §5](nested-cuts.md#5-a-computable-test-for-the-threshold). Make it compute the following normal code for x or S. Recursively encode a variable as itself, a binder by encoding its body and an application u v by i û v̂. Around **each** resulting node in this recursion put m leading applications of i, meaning i(i(…)), with m greater than every weight of the chosen source. Abstract i outside. No work at an arbitrary free t is used. The printed code applied to I reaches the literal input and from zero puts at least m on every node. Use the same guarded T and program-index recursion as in the cited installation. All guard counts and weights are finite parts of the trial, checked before emitting its code. In particular no trial must be run to write the operator. The link at a successful trial equates B[x] with B[S] by the two expansions, hence x=S by fixedness.

**Consequence.** Every route from S, a raw print or an approved input with bounded lower limit p eventually follows the designated route of some approval or S, after finitely many transfers. Use the specified weights on each input and zero at raw prints. Each old or auxiliary transfer cannot increase p by the inequalities and monotonicity. At a fresh wrapper the raw start at zero is again available. Every raw now goes straight to a decoder. Resetting from its output to the prescribed input weights strictly decreases p. Thus there can be only finitely many such exits. This proof concerns individual infinite routes and does not need them to meet P.

With negative approvals this proves P≠S. Indeed a transported P route would have finite p and remain in E, impossible on either kind of designated route by §3. The earlier proof that the negative test excludes α uses the two-pass tag, normal generators, persistence and the negative walk. It needs no lower bound on the length of raw padding. One can also take α outside E as an explicit hypothesis for just this separation assertion. No such hypothesis is used next.

## 5. Reading a sibling to the right

Use strictly positive integer starting weights. Positive assignments on any one finite spelling are comparable in both directions up to a single finite factor. This remains true under all further common steps by the affine rule. In particular transport over **any fixed finite β zigzag** changes all readings on a route by at most one multiplicative factor in both directions, simultaneously at all depths. At a forward step compare the induced weights to the next chosen weights. For a backwards step use that same comparison in reverse. Positivity is needed here.

For each n≥0 and k≥1 record W(n,k) on a route as follows. In its field at depth n, if the selected wrapper is still at the root stage, expand once at the front to bury it in a child. Consider the child of that root stage containing the selection. Take its k-th sibling **to the right**, extending the tail by back expansions as needed. Read the weight at the application of this sibling stage to the rest of the tail.

This application never fires since its operator has no binder reduct. A front can prepend another child and prefix a weight to the whole old tail. The measured root lies strictly inside that tail, since the selected child precedes it. A back step appends and cannot alter an existing position. Work in a sibling stage does not touch its application to the rest of the tail. At higher levels the selected wrappers travel whole. These facts in the common labelled completion give well-definedness and exact transport before resetting weights. Using the k-th position from the left, or allowing k=0, would not justify this argument.

On the designated α for a comparison of §4 one has

    W(n+1,k) ≥ W(n,k)                                                   (3)

for all n,k. Read in U on the transported route, first with the weights from a₁ then those from b₁. These are precisely the two entries in (3) in that order. The inequality follows by comparing all the resulting weights at the same application. This uses the **entire** inequality at U. It applies to S as well.

## 6. Fixed points storing more children at each return

With a indicated as a subscript let

    Lₐ(v) = H(s(t₀), U₀(t₀), G(s(t₀))) v,           Y₀ = λa.G(t₀).

Use the actual installed p,q in all expressions. Then G(t₀) →⁴ Lₐ(G(t₀)). For any integer b≥1 let

    Yₙ₊₁ = λa.Lₐᵇ(Yₙ a)
    R = λr y a.a D (H(t₀, r r (λc.L_cᵇ(y c)), y a))
    X_b = R R Y₀.

In particular Y₀=Y₁ by b actual back expansions and the supply to Y₀. Thus X_b is fixed. Its first two steps give the field with input R R Y₁ and tail Y₀ a, convertible to G(t₀), hence to the required field on X_b. This verification works for **any** installed programs. Repeating in the old wrapper gives a distinguished infinite route. All the interior tag readings on it stay bounded since the literal D inside R is copied intact at every step.

Take any fixed positive weights on X_b with maximum M. On its distinguished route we have

    W_b(n,k) ≤ 5M+1     for 1 ≤ k ≤ bn,
    W_b(n,k) ≥ k−bn     for k > bn.                                    (4)

Indeed after burying the old wrapper by one front the following tail is Yₙ a. Each of the first n supplies on the right spine gives b prepared children and the remaining application, eventually Y₀ a. The R halves are copied with no change inside, since they are carried as closed terms and we use just their two head steps. Each Yⱼ binder has its original weight plus at most one occurrence weight from y in R upon use. The application supplying its argument has weight at most M before the extra front, and any accumulated weight of that argument goes only to occurrences of a. Thus the first L application of each prepared block receives at most M+M+2M+1. The remaining L roots in the block have weight at most M. The front can add at most M once at the top. These estimates use the constructor **inlined**, with no extra substitution of the entire tail through an iterator.

After those children the tail must be extended from G(t₀). At each four-step block the copy of g supplied as the second argument of the next G gains at least one from the occurrence q. The operator g of that next G also comes from the current second argument and gains at least one. The operator weight passes through the four head contractions to the new application of the child to the remaining tail. Hence its ℓ-th such application has weight at least ℓ. For zero initial weights the argument would fail. The recursive g could have weight zero at each occurrence.

**Exclusion.** No suffix of this route, after any fixed finite transport, has (3) with any positive weights. At a fixed starting row i the costs at k grow without bound. At row i+k they are bounded independently of k by (4). A single common factor in both directions cannot reconcile this with (3). Trimming the first i rows in the route costs just one such factor, since reaching the selected payload is a fixed finite operation.

If X_b=S, transport to S. The route has finite p even after changing to the unit weights of S. By §4 we eventually obtain a suffix on a designated route. All finitely many intervening paths can be compared using positive weights, including reweighting raw spellings positively **for the comparison of W only**. This contradicts exclusion. The same argument rules out an eventual entrance to any raw print. In particular a transport to X_c must stay on its distinguished route forever. Indeed at the first disagreement the other choice is either fresh or in the prepared tail. The latter children have exactly the installed raw U₀ in their initial wrapper, and any additional choice there comes from another raw print. We can expose the whole prepared prefix literally by supplying Yₙ down to Y₀. A finite common labelled completion then gives the stated entrance.

For b<c take k=cn and let n grow. The costs on X_c stay bounded, while on X_b they are at least (c−b)n. Finite transport is impossible. Thus the X_b are pairwise inequivalent fixed points. This proves the count ℵ₀ in §4 by countability of syntax. The infinitude argument also allows a comparison advancing a fixed stride m≥1 of designated layers, with dominance on its last input and the raw inequalities on all side departures along the way. The stride can vary between approvals. Once on one repeated comparison, (3) becomes W(n+m,k)≥W(n,k), still impossible at rows i and i+mk.

## 7. Limit of the argument

On the original schedule (1) controls agreement, and §3 gives an actual infinite sequence of increases if the two targets merge. The additive first-exit series of [Exit scores](exit-scores.md) and a bound just on the first disagreement do not account for these transfers. The sufficient condition in §4 pays even for applications on ancillary branches of the calculation. The obstruction in §§5–6 uses precisely such applications. It rules out repairing the proof simply by trying different spellings in that test.

Freeze this version of the balance test. The next question is whether a certificate can address **only** changes in the ultimate tag reading of routes reaching P, including when the cost was paid inside a formerly stored argument. The new fixed classes of §6 need not be different in the absence of the inequalities. In particular the upper bound on the original candidate and the separation here are for different rules.
