# Which action embeddings can preserve all predecessors?

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7745079059) · [Delayed seed](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7745332173) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7745375558) · [Review and checks](../reviews/orbit-returns.md)

Use closed untyped terms up to β, including terms with no normal form. Write B x = λs.s x, ⟨u,v⟩ = λs.s u v, and W x = ⟨K,x⟩ for one fixed closed field K. A **component** consists of points whose forward orbits meet, allowing different numbers of steps. A point has depth at least d under F if it has a d-fold predecessor, equivalently it belongs to im Fᵈ.

* There is **one** K and a closed term E such that for **every closed injection** C the map x ↦ E C x embeds its entire action into W as a union of whole components. It preserves all predecessor depths and all periods. Distinct operators have disjoint components. Yet every partial computable β-invariant classifier total on W-fixed inputs gives a **single** answer on all their encoded fixed classes together. This holds even for classifiers on the promise of a prescribed **least** period.
* At B a single failure of unlimited depth has the opposite implication. If H(F x) = B(H x) on all closed x and even one H t lacks a predecessor at some finite depth, we can computably exhibit infinitely many different F-fixed classes. Even an injective F with **one** periodic point can require the extra field. Every representative of any K that permits such a failure at finite fixed count must generate **every closed term** as a literal subterm in a reduct.
* On syntax, a computable periodic embedding of proper injections always extends to a computable embedding preserving whole components. If a computable equivariant return exists on all periodic points, it too extends. Thus the obstruction on names is already entirely on the periodic part when we can choose how to extend the embedding.

In particular every possible fixed count occurs on a closed range of whole components of this same W. Even finite counts above one can be obtained there unconditionally if the induced action need only be computable on names. Section 6 spells out the difference from the [original problem](../research/problem.md). These are ordinary results.

## 1. The counter and the fixed field

Use I = λx.x and tuples [u,v,w] = λs.s u v w. Take the [counter of Rate transfer](rate-transfer.md#6-an-encoding-of-the-whole-action), writing all expressions with arguments as templates with fresh binders.

    T = λc x z.[c,c x,z I]              P = λp q.p p (q T)
    A(C,x) = λz.P P [C,x,z]             g a = λz.a(z I).

One advance gives A(C,x) = g(A(C,C x)), even with C,x free. For k,l ≥ 0,

    gᵏ A(C,x) = gˡ A(H,y)
    iff  C = H and ∃i,j ≥ 0, k+i = l+j and Cⁱ x = Cʲ y.                 (1)

Indeed reduce under the binder, collecting k copies of I applied successively to z. By the [orbit comparison](open-invariants.md#1-two-exact-invariants), two calls of P P agree exactly when their states meet after some advances on each side. At every weak head stop the last argument is still the current state. Factor reductions to a common reduct to see a common reduct of those last arguments. After i steps the state here gives the triple with last field z Iᵏ⁺ⁱ. The rigid last fields force the index equation, and the other fields give the rest. Conversely advance to the prescribed triples under the binder.

Use a closed one-block classifier J with

    J a = K  iff  (∃H,t, a = A(H,H t)) or (∃d > 0, gᵈ a = a).          (2)

The right side is a nonempty computably enumerable (c.e.) β-saturated predicate. Take [the single-block construction](joint-images.md#2-one-exceptional-equivalence-class) with K the value on A(I,I). Only (2) at closed inputs is required. The construction uses the published partition theorem as in [C010](../research/claims/C010.md).

    D = λd a.⟨J a, d d (g a)⟩           S(a) = D D a
    E C x = S(A(C,x))                   W x = ⟨K,x⟩.

Thus S(a) = ⟨J a,S(g a)⟩. At a = A(C,C x) we get

    E C (C x) = W(E C x).                                                (3)

For arbitrary C put x ≃ y when Cⁱ x = Cⁱ y for some i ≥ 0. The C-action on this quotient is injective. For injective C this is simply equality. We claim

    J(gᵏ A(C,x)) = K    iff    ∃t, x ≃ Cᵏ⁺¹ t.                            (4)

The first test of (2) gives exactly this by (1), with j = k+i. For the periodic test, (1) at k and k+d gives Cⁱ⁺ᵈ x = Cⁱ x for some i. Thus x is periodic on the quotient, with a predecessor there of every depth. Conversely quotient periodicity gives periodicity at every offset k by (1). In particular there is no extra hit from adding the second test in (2).

## 2. Equality and every predecessor

For arbitrary closed a,b we have the exact kernel

    S(a) = S(b)  iff  ∃r ≥ 0, gʳ a = gʳ b and
                            J(gⁱ a) = J(gⁱ b) for every i < r.          (5)

For necessity use induction on the size of a common reduct. By [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) a reduct is a pending application with last argument reduced from a, or a pair of reducts of J a and S(g a). This follows by stopping before either of the two head steps, or at the resulting binder. In a pending comparison recover a = b. Exposed pairs compare both fields, with a strictly smaller common reduct for the second. Sufficiency is by unfolding r times. No restriction on reducing inside J is necessary.

In fact S is injective on states having a binder reduct. For r > 0, apply gʳ a = gʳ b to λv₁…vᵣ.z with z fresh. This gives a z = b z, hence a = b by abstracting over z and reducing via the two binder reducts. No η-rule is needed. Consequently E C x = E H y exactly when C = H and x ≃ y, by (1) at offset zero. By (4) the first d fields of E C x are all K exactly when [x] has a d-fold predecessor on the quotient. Testing the last of the d fields suffices for d > 0. This is exactly membership in im Wᵈ by cancellation of pairs.

The image at C is forward closed by (3). Any immediate W-predecessor is already the image of a predecessor by the depth test and injectivity of W. This proves closure under whole components. It also proves disjointness of components for inequivalent C,H. The actual periodic C-classes map bijectively, preserving phase and least periods, to the periodic classes in the image. Indeed Cⁱ⁺ᵈ x = Cⁱ x lifts the quotient class to an actual periodic point by advancing x by a multiple of d at least i. Equal-time agreement between periodic points implies equality by advancing to a common multiple of their periods.

There is no need for the induced injection on the quotient to miss a point. For a proper injection C, however, each missed point x gives an E C x with no predecessor. This is what the earlier encoding into B in [Rate transfer](rate-transfer.md#6-an-encoding-of-the-whole-action) could not do. Every output of that encoding has a complete history.

## 3. The entire periodic promise of the stream

In fact

    Wᵈ S(a) = S(a)    iff    gᵈ a = a                (d > 0).            (6)

In the forward direction J a = K and S(gᵈ a) = S(a). By (5) we have gʳ⁺ᵈ a = gʳ a for some r. In fact g has no transient predecessors of periodic points. For r > 0 apply both sides to λv₁…vᵣ.z, with z fresh, and contract the r trailing arguments I to obtain a(z Iᵈ) = a z. If a had no abstraction reduct, the last operands would cancel by confluence, impossible with z free. Thus a has a binder reduct and abstracting over z gives gᵈ a = a by β. For r = 0 this already holds. For the reverse direction all states on the cycle pass (2). Unfold d times. This argument would fail for a general state transition with transient predecessors. Accepting all states in (2) would also destroy the predecessor test (4).

Let a,b be any two g-periodic states with a common return time m. Then

    c(t) = λz.t (a z) (b z)

is gᵐ-stationary for every closed t. Choosing the two projections gives a,b since periodic states have a binder reduct. This uses only β. Therefore a partial computable classifier total on the Wᵐ-fixed inputs and invariant there is constant on all S-values on that promise. Compose with t ↦ S(c(t)) and use [precompleteness](marked-answers.md#2-what-a-classifier-can-see).

Even if the classifier is promised only **least period m**, it gives the same label at any two S-values of that least period. Suppose their labels differ. Prepare a term t waiting on its own code. On a certificate that S(c(t)) returns before m, return the first projection. On a classifier result return whichever projection has a different label. Use a fixed interleaving and obey the first event. The first instruction contradicts the least period, and the second contradicts the classifier since the final class now has least period m. In the absence of both events the class already has least period m by (6), so the classifier must answer. This is impossible. One may also wait on classifier results on any name certified equal to S(c(t)).

Thus the conclusion holds for **all** actual fixed classes of every C under E, simultaneously. A computable decoder exists on the periodic image of each C by searching for actual periodic names and conversion certificates. If the fixed set of C is finite, no partial computable β-invariant map on all W-fixed inputs into that set can recover even two different fixed answers. Compose with search against the exhaustive list. This remains true with the promise restricted to W-fixed points of the form S(a). The obstruction holds for m-periodic answers as well when different answers are classified on that promise.

## 4. What the fixed field must contain

Let H and F be closed, with

    H(F x) = W(H x)    for all closed x.                                 (7)

Suppose H t is outside im Wᵈ for some closed t and d ≥ 1. We may equally use B in place of W throughout (7) and the test.

**Theorem.** For B there is a computable sequence of pairwise inequivalent F-fixed classes. For W the same conclusion holds if some representative K₀ of K fails to generate some closed term Z, meaning no reduct of K₀ contains Z as a literal subterm up to bound renaming. One need not know t or d.

Here is the slow seed. Fix a normal program Q with Q I u v →* F u, and a normal program C with C I u v →* Z. To make them, put a fresh i before every application of the original closed expression, abstract over i,u,v, and for Q use i applied to the translated F and then to u. For B take any Z. For W we can uniformly take the [universal generator of C007](../research/claims/C007.md) as Z, since any representative generating Z would generate every closed term. Write r Iʰ⁻¹ r for h−1 arguments I followed by r. For h ≥ 1 use

    Dₕ = λa₁…aₕ₋₁ r q.q I (r Iʰ⁻¹ r q) (r Iʰ⁻¹ r C)
    R = Dₕ Iʰ⁻¹ Dₕ                  Xₕ = R Q.

There are exactly h compulsory steps from R to λq.q I (R q) (R C). Before completion each pending stage has an application root, is closed and has exactly one redex. In particular every pending stage can generate Z by completing the steps and reducing the new R C. We have Xₕ →* F Xₕ, even when F or Z diverges.

A prefix of length n means n literal layers λs.s (–) for B, or n pairs with first fields reducts of K₀ for W. The innermost tail is **closed**. In particular a local name carried in a permanently inactive piece of the tail invalidates the prefix. These prefixes persist under reduction.

If H Xₕ reaches a prefix of length n ≥ d in p parallel rounds, then

    p ≥ h(n−d+1).                                                        (8)

Mark R in Xₕ. At the last step of a pending mark, mark the two new copies of R. Exterior reductions may copy or discard marks. In a round only redexes present at the beginning contract, inside first. At each succession h rounds along that lineage have therefore been paid since the previous succession. With k = ⌊p/h⌋ no lineage has more than k successions.

Interpret a pending mark after j successions by Tₖ₋ⱼ where

    T₀     = λq.t
    Tᵢ₊₁   = λq.q I (Tᵢ q) (Tᵢ C).

A step of the mark preserves this reading literally, also at succession. Ordinary steps replay by substitution, since marked stages stay closed and no pending stage is a binder. The initial reading is H(Tₖ Q) = H(Fᵏ t). At the prefix endpoint no marked stage can be a displayed binder or a spine headed by its bound variable. None can be inside a first field either, since such a field could then generate Z. All surviving marks therefore lie in the tail, and replacing them by closed terms keeps the tail closed. This proves H(Fᵏ t) ∈ im Wⁿ, or the analogous conclusion for B. By (7) and cancellation, k ≤ n−d is impossible.

For any fixed output Y choose a join of Y with one literal layer containing Y, using K₀. Let b be the number of parallel rounds on the Y side. The directed comparison to n layers containing Y then costs at most bn by the [parallel diamond and substitution rules](join-cost.md#1-what-changes-when-we-apply-f). Its endpoint exhibits the required prefix. Any other representative of the same fixed class has cost at most bn plus a constant by one more comparison. Consequently (8) forbids H Xₕ from agreeing with Y as soon as h > b. Start at h = 1 and choose successive h above all the preceding bounds, found by positive search for joins. The search may use K instead of the unknown K₀. At any depth n, advancing the n fields of the target to compare with K₀ costs just a constant, the directed cost from K to K₀, since the comparisons are simultaneous. This changes no slope. Thus the algorithm needs just F,H,K in the W case.

**Necessity at a singleton.** Take the proper injection C given by [C010](../research/claims/C010.md) on a constant operator. It has only one periodic class. For example I is missed since the outputs are pairs. By §2, E C I has no W-predecessor. Hence **every representative of the single K in §1 generates every closed term**. At B any closed map obeying (7) for this C must take every input to an orbit with predecessors of all finite depths. This is a difference already at count one. The argument never subtracts a delay paid in one branch from the work in another branch of a join.

### Reading an entire finite list from one field

Keep (7) at W and assume finite fixed count. Let L,R′ be first and second projection. For every t, H t is now an infinite sequence of **closed pairs**, in the precise sense that every finite prefix can be exposed with closed fields and closed tail. Its fields

    hⱼ(t) = L((R′)ʲ(H t)),     j ≥ 0

can all be read by changing pending seeds in reducts of any one representative K₀. More precisely choose any closed Z in the slow construction. There is a single h such that for every m ≥ 1 some reduct of K₀ with a fixed collection of disjoint pending stages of R, carrying nonnegative integers e at those sites, has the following property. For any j < m and closed t replace each designated site by

    Tₑ₊ₘ₋₁₋ⱼ       built with t as above.

The resulting expression gives hⱼ(t). In particular one field, with the same sites for all j,t, suffices for an arbitrarily long list. With no sites the only possible reading is K.

Indeed the finite list of classes H Xₕ has one common upper slope b for the cost of prefixes with first fields reducts of K₀. One may take b from joins using K, independently of the representative K₀. Pick h > b and then n with a prefix obtainable in p ≤ bn + O(1) rounds from H Xₕ and ⌊p/h⌋ ≤ n−m. The additive term may depend on h,K₀. The same prefix reading works at **any** cutoff k between ⌊p/h⌋ and n, even with marks in first fields. It gives H(Fᵏ t) = Wᵏ(H t) with n displayed pairs, all fields and the tail closed since all replacements are closed. Cancel the first k layers. With k = n−m this gives m pairs for H t. With k = n−1−j the last field reads hⱼ(t). At each mark in that field take e = n−m minus the number of successions of that mark. This gives exactly the displayed instruction.

For the universal W with C,H chosen as the singleton injection and E C above, one may take t outside im C. The first reading then differs from K by (4), so even for m = 1 at least one occurrence is necessary. This explains why the argument for B cannot be reused by merely looking at the second fields of pairs.

### Why the input has to be closed

The statement in §1 uses only closed inputs. The law (3) cannot in general be read with x free. In fact let C be any proper closed injection. If J(A(C,C z)) = K openly, then its left side reduces to a closed term. Mark the entire body P P [C,C z,u] inside the abstraction on u. With u replaced by any argument the body is still a zero, by its infinite head calculation. Every reduct of that body still contains z, even after replacing u by any term, provided z remains a free parameter. To see this, factor to a head stop. The last argument reduces from a state whose second projection is Cⁱ⁺¹ z. Losing z in this argument would make that iterate constant on closed inputs, contrary to injectivity. The same reasoning applies after any substitution for u, renaming surrounding binders away from z. If marks nest on substitution, track only the outermost ones. Thus a path to a closed term must eliminate all marked copies. Replacing the body by the corresponding one of A(C,t) for arbitrary closed t and replaying exterior steps gives the same result, since no marked body ever supplies an abstraction. This says J(A(C,t)) = K for every t, contradicting (4) at a missed point. Projection to the first field now rules out an open (3). The argument concerns this particular implementation.

## 5. What changes on names

Here we may choose the embedding off the periodic part. A **computable** map on classes produces a name on syntax, respecting β. An equivariant map takes each step of one action to a step of the other. A return r for an embedding e satisfies r e = identity. Take two computable proper injections f,w on the closed classes. Write Per for the periodic part of each.

1. Every computable equivariant embedding Per(f) → Per(w) extends to a computable equivariant embedding of all classes whose image is a union of whole components.
2. Given **any** such whole-component extension, every computable equivariant return on the periodic parts extends to all classes while still returning that entire embedding.

These use [A113](equivariant-numberings.md#2-extension-theorem) with literal names on just the source side. Here are the details. As there, all waiting names are obtained simultaneously by precompleteness and program self-reference. Their programs obey commands in one common schedule. Certificates are tested fairly by bounded enumeration on the unchanged syntax.

For 1, give each source name a waiting target name. Group the active records under a root (x,y) with y still waiting. At offset i ≥ 0 a member denotes (fⁱ x,wⁱ y), by instructions already given and finite equality certificates. On evidence of source periodicity retire the group, commanding y to give its prescribed answer. On a source meeting of different groups cancel common powers to get x₁ = fʲ x₂. Command y₁ to give wʲ y₂, adding j to the offsets of group 1 and using root 2. A source meeting with a retired record forces periodicity, as does a meeting of different total offsets in one group.

Also test for target meetings. A periodic target root is impossible while active, since we could command it to give a missed point. The same applies to meetings with retired targets or different total offsets within a group. At a meeting of two active groups command one root to give a fixed point and the other a missed point. Their orbits could not meet. Finally if an active member at offset i has a target predecessor of depth j > i, command its root to give a missed point. At the first of these contrary orders stop the schedule. Earlier relations persist, so the positive certificate would then be false. No such stop occurs. All searches for prescribed answers use a witnessed periodic source. No decision on eventual retirement is needed.

This gives a well-defined equivariant injection. Indeed each source meeting eventually relates the two records with those offsets, or has both prescribed, and any target meeting must likewise be explained by offsets or the prescription. At each certified depth the source has a predecessor too, by its offset or periodicity. Injectivity of w gives whole components.

For 2 prescribe the desired return on the c.e. union of Per(w) with the image of the embedding. Use the given periodic return and the inverse by search, agreeing on the overlap. This union consists of whole components. Use the same schedule from w to f, retaining only source meetings and retirement, now retiring on membership in this union. A meeting with a retired record implies membership. Unequal offsets within a group imply periodicity and hence membership. The same record argument gives a well-defined equivariant map. There is no need for it to be injective.

In particular the periodic embedding of §2 into W can also be used with B in place of W by composing with the encoding of [Rate transfer](rate-transfer.md#6-an-encoding-of-the-whole-action) **on periodic points**. The resulting periodic embedding always has a computable whole-component extension for proper f. Section 4 rules out any closed implementation of such an extension at finite count. And any computable return separating two fixed classes at finite count would already fail on the periodic prescription, by pulling back along the encoding from W.

## 6. The scope of the count

A single W works even for actions computable on names. For a computable injection σ on the closed classes use [A115 §§1–2,4](represented-actions.md#1-the-representation) with the total raw graph x ↦ [x]. This gives a closed injection d and closed injection C with C(d x) = d(σ x) and image of d a union of C-components. Its literal list uses the c.e. graph of σ on names, without requiring σ to be a closed term. Composition with E C gives a **closed injection** e with whole-component image for W. The induced action e⁻¹ W e is σ.

Thus for every n ≥ 1, [the A006 shift](../research/approaches/A006.md#a-concrete-shift) transported to closed classes by [the numbering isomorphism](../sources/README.md#computable-maps-of-β-classes) gives a closed range meeting exactly n W-fixed classes and no other W-periodic classes. The shift has no other periodic points by [A113 §5](equivariant-numberings.md#5-consequence-for-the-count). The ambient W itself always has infinitely many fixed classes, for example by encoding the identity in §2. Its extra classes cannot be ignored.

For an ordinary closed F, applying C010 first supplies a proper closed C preserving the entire periodic action. In this case we get both the closed embedding and an induced action implemented by ordinary application. In the other direction, implementing e⁻¹ W e by a single closed term would give exactly the count in that range. Choosing the particular A006 ranges additionally requires absence of proper cycles. No choice of range realizing a finite count above one with an ordinary induced action is known here.

The predecessor defect and the classifier obstruction are independent issues. Even an exact embedding of the whole action with all depths preserved need not admit a computable return on all fixed inputs. Can an ordinary induced action with a finite exhaustive list of at least two fixed classes force a return on the stationary states of §3 separating two of them? The argument on names permits precisely the counterexamples where ordinary application is missing. [Q001](../research/questions/Q001.md) stays open.
