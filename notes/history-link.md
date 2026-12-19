# Prescribing the entire action away from cycles

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7861426765) · [First tree](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7861473382) · [Lift](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7861534605) · [Generalization](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7861575916) · [Review and replay](../reviews/history-link.md)

Can a changing history of distinct predecessors protect a proposed second fixed point? Every computably presented rooted tree can already occur at a **single** fixed point, with no other periodic class. We can prescribe the entire action on any computably enumerable quotient once its **periodic part alone** is represented. The construction controls the predecessors among **all** finite closed terms, including divergent ones. For a class of actions allowing branching, §6 also characterizes computable conjugacy to closed application.

## 1. Statement

Write Λ for closed untyped terms modulo pure β. Give a set M by a total surjection from the natural numbers, with computably enumerable (c.e.) equality of the points named. Let T be any total computable map on names respecting equality. Two points belong to the same component if their forward paths meet, possibly at different times. Periodic means returning after some positive number of steps. An embedding is injective on classes and intertwines the actions. Computability on a promised set requires answers only there.

**Theorem.** Suppose B is closed and we have a computable embedding

    h : Per(T) → Per(B).

There is a closed G and a computable embedding X of M into Λ for G, with the following properties.

1. First projection identifies Per(G) bijectively with Per(B), respecting the action and all return times. On the periodic part of X it gives h.
2. For every v in M and every closed y,

       G y = X(v)    iff    y = X(u) for some u with T u = v.             (1)

3. For all closed x,y,

       G x = G y    iff    x = y or
                     x = X(u), y = X(v) for some u,v with T u = T v.      (2)

The image is a union of whole components. Outside it there are only the unmatched cycles of B without additional predecessors and unbranched shifts on the naturals or integers. There are infinitely many one-sided shifts. In particular if h is onto, **every** periodic point and **every** branching point is accounted for inside the prescribed copy. Conversely any such embedding with this periodic correspondence requires the hypothesis by restriction.

When M is Λ, X can be a **closed λ-term** if we are given a closed b implementing

    b(T v) = B(b v),           b(v) = h(v) on Per(T).                    (3)

In general the embedding is on names. In particular take any closed T, B = T and b the identity. Then X is a closed section of first projection. Or take an arbitrary computable T on Λ with only one periodic class and B constant. The constant label gives a closed X even if the map T is available only on syntax.

This combines the [periodic lift](congruence-feedback.md#5-leaving-one-component-free) with a variant of the [representation by links](represented-actions.md#1-the-representation). The latter works without a periodic hypothesis and gives infinitely many extra fixed classes. The [fixed endpoint construction](fixed-endpoint.md#1-the-general-construction) includes operation tables but isolates its periodic point. Here we allow arbitrary entry into cycles, extending the [leaf](wrapper-pairs.md#4-prescribing-the-other-predecessors) and [finite chain](rewired-proofs.md#5-exact-waiting-times) constructions. We do not require operations on the copy other than T.

## 2. Getting labels on names

We first extend h to a computable b satisfying (3) on names. There is no injectivity requirement on b outside Per(T).

Identify u,v when Tⁿu = Tⁿv for some common n ≥ 0. This is a c.e. equivalence by advancing to a larger time. The induced action S is injective. Its periodic classes correspond computably to the original periodic points by the [common-time argument](equivariant-numberings.md#4-allowing-arbitrary-forward-maps). Indeed Tⁿ⁺ᵈu = Tⁿu with d positive gives a periodic representative Tᵐu for any multiple m of d at least n. Periodic representatives agreeing eventually at a common time already agree, by taking a common positive return time large enough. This transfers h to Per(S).

Use the [one-sided waiting argument](orbit-returns.md#5-what-changes-on-names) with **only source tests**. For each literal name of the quotient by common time prepare a waiting closed term. A command can specify a term to which it will be β-equal. This uses [precompleteness and program self-reference](equivariant-numberings.md#1-setting). No program needs an answer before naming the waits.

Introduce the names in order. Each starts a group with root (u,w) consisting of its source point and waiting target term. A member at offset i ≥ 0 has source Sⁱu and target Bⁱw. The root wait is still unused. Dovetail periodicity and meetings of arbitrary nonnegative iterates on every introduced name.

* If a group has a periodic member, its root is periodic by injectivity. Give the root wait the transferred h value and retire the group. All its offsets have the prescribed values.
* A meeting with a retired group or a meeting within a group at different total offsets certifies periodicity. Equal offsets in the same group already agree on both sides.
* For two active groups, cancel common powers of S in the meeting, ordering the roots to get u₁ = Sʲu₂ for j ≥ 0. Give w₁ the instruction to denote Bʲw₂. Add j to the first group's offsets and keep the second root.

Every source meeting is respected, whatever the unused waits eventually do. In particular equality and the single-step equations hold. All searches for periodic answers are on certified inputs. No cancellation for B is used. Compose with the quotient map to get (3).

## 3. A closed operator with a controlled list

Use a [list classifier](../research/claims/C021.md) K. Equality of its outputs is the **least equivalence** containing β and its printed pairs. Write

    A(i) = ⟨0,ī⟩,                D(t) = ⟨1,t⟩,
    X(i) = ⟨b(i), K(A(i))⟩,    G t = ⟨B(π₁t), K(D(t))⟩.

Here 0,1 are distinct normal tags, ī a Church numeral for the written name, and pairs and projections are Church terms. We will identify A packets of equivalent names in the kernel of K. In the closed version on Λ with (3), replace ī by the term named by i itself and use application of b. A packets that then agree already have equal source values. This gives one closed X.

For k > 0 and Bᵏ z = z define

    Rₖ(z) = ⟨z, point(λw.π₂(Gᵏ ⟨z,w⟩))⟩,
    point(H) = (λu.H(u u))(λu.H(u u)).

First projection commutes with iteration. The second field returns by unfolding point. A positive iterate is a pair, so Gᵏ Rₖ(z) = Rₖ(z). Print the following links unconditionally, searching for the indicated finite evidence.

* D(y) — D(y′) for periodic G inputs with equal first projections.
* A(i) — A(j) for equal names in M.
* A(i) — D(Rₖ(Bᵏ⁻¹z)) when Tᵏi = i, z represents h(i) and k > 0.

The first links imply G y = G y′, hence y = y′ by advancing to a common return time. Thus these links are β-diagonal. Every periodic z for B has a **unique** periodic lift R(z), independent of the chosen return or spelling. The lift respects the action by uniqueness, and the two directions preserve all periods. In particular Rₖ(Bᵏ⁻¹z) is the periodic predecessor of R(z). The third links now give X(i) = R(h(i)) on every periodic name by (3). No pair expansion on arbitrary inputs is used.

The remaining links are

    D(X(i)) — A(T i).                                                   (4)

Print them in batches as specified below. A printed (4) gives G X(i) = X(T i) by (3). It is already valid for periodic i by the unconditional links.

**Finite programs.** Take a single numerical index for the stream of links. From a proposed index one can write the classifier text, G and every X(i) and Rₖ(z) without running the stream. At a list address check a bounded trace for the indicated output and otherwise print equal fillers. Use all bounds. The two endpoint computations can decode the written terms [as in the literal-syntax construction](congruence-feedback.md#3-self-reference-and-exactness). Apply the program recursion theorem so that all proof searches concern those exact finite terms. Simulate the unconditional searches and the batch procedure independently. In particular a delay in the latter cannot withhold any unconditional pair. There is no operation extracting syntax from an arbitrary argument of G.

## 4. Pausing the actions

At stage n print (4) at name n. Check all finite proofs with codes at most n of the following forms, including the names as part of the codes. **Pause before the next stage** until the indicated confirmations have been found.

| Observed proof | Confirmation by search |
| --- | --- |
| X(i) = X(j) | i and j denote the same point of M |
| Gᵏ X(i) = X(i) for k > 0 | i is periodic for T at some positive time |

Use actual β proofs, including arbitrary intermediates. The right tests are c.e. They may involve names not yet reached by the batch schedule.

Reason about the entire stream that this program actually produces, even if there is a permanent pause. Work on the **final quotient** M. A source is active if any of its names prints (4) or if it is periodic for T. X is well defined by (3) and the A identifications. Call u private if

* X(u) = X(w) implies u = w, and
* periodicity of X(u) implies periodicity of u.

For v in M consider the packet set

    H(v) = { A(i) | i names v } ∪ { D(X(u)) | u active, T u = v },       (5)

including all β-equivalent spellings. Every effective link is within one such set, apart from β-diagonal links. In particular a periodic predecessor in the third unconditional rule is X of the predecessor on the T-cycle. The only possible overlaps of different sets are at their D packets.

**Step.** If all active u with T u = v are private, H(v) is disjoint from every other H. Indeed a shared D packet gives equality between a private child and another named input, hence the same source and target. So by minimality of K the entire kernel class of any A for v is H(v). Conversely every member is connected to that A by the printed links. By second projection, and the action equations for the reverse implication,

    G y = X(v)    iff    y = X(u) for some active u with T u = v.         (6)

Also X(v) = X(w) forces v = w by the A packets. If X(v) is periodic it has a periodic predecessor. By (6) this is a private child, hence periodic in M, and so is v. Thus v is private. The step includes an empty set of children.

**No permanent pause.** Otherwise there are only finitely many active nonperiodic sources in M. No periodic source maps to a nonperiodic point. The active edges among nonperiodic points form a finite acyclic graph, with arbitrarily many other isolated vertices allowed. Induct on the maximum length of an incoming path there. The step proves all nonperiodic points private. Periodic points are already distinct from each other by h and projection. They differ from all remaining points by the result of the induction. Hence every requested confirmation is true. The finite batch must finish, a contradiction.

All links (4) therefore appear. All points are private by the two tests and fairness. Now (6) holds at **every** v, even over an infinite backwards path where there is no well-founded induction. This proves (1). An unlisted input x has its D packet in none of (5), so equality of its image with any other image gives x = y. On listed inputs use the action and privacy. This proves (2).

The complement is invariant both ways by (1), with injective action there by (2). An injective self-map has only cycles, one-sided shifts and two-sided shifts as components. For the infinitely many one-sided shifts take Ω ī for all i, where Ω = (λx.x x)(λx.x x). Their only steps are self-steps, so they are distinct and none is a pair. Thus they are unlisted with no predecessor. This completes the theorem.

## 5. What the argument cannot separate

For a concrete complete history take the naturals with T(0) = 0 and T(i+1) = i, and B constant. Write Pᵢ = X(i). There is exactly **one** periodic point P₀. For each k > 0 the only nonsingleton fibre of Gᵏ is

    {P₀, P₁, …, Pₖ}.

Indeed this is true on the given action, and every outside component is an injective shift. With a single chosen periodic anchor one can likewise realize any computably presented rooted tree, with G mapping a child to its parent and the root to itself. A c.e. parent graph on the numbered vertices suffices if it gives an answer at every vertex. One can add arbitrary computable components without cycles. A merger with the original fixed class is thus compatible with an unlimited supply of distinguishable predecessors.

Here is the precise finite control. On a finite action retain all cycle edges and any subset of other edges. Forget the prescribed separation of cyclic vertices. Require a map X of the vertices respecting the retained action and the following test. If X(v) = X(w), then A(v), A(w) are connected in the bipartite graph with distinct A vertices and D vertices indexed by X values, using the links A(T u) — D(X(u)) for retained sources u.

**The possible identifications are exactly the forward-invariant equivalences on the cyclic vertices, leaving every other vertex separate.** The induction in §4 needs no separation of cyclic vertices to prove privacy off the cycles. For this test alone one can drop the periodicity clause of privacy and use only the A comparison in the step. On the cycles forward invariance is necessary. Conversely if two cycle vertices are identified, their predecessors are identified too, by applying one less than a common positive period. The two A vertices are then connected through that predecessor value. The quotient action itself witnesses the test.

These possibilities also occur with closed operators. Apply §1 to the quotient action. For the permutation σ on its r cyclic vertices take distinct r-way selectors cᵢ and B = λu.u c_{σ(1)} … c_{σ(r)}. The selectors provide the required periodic embedding. Use the quotient map followed by X on the original vertices. Extra periodic classes outside the copy are allowed in this test. For the complete collapse to one cyclic value, a constant B even excludes all extras. The finite comparison conditions alone cannot force the two distinct roots needed in the original problem.

## 6. A criterion on the entire space of names

Suppose the numbering of M is precomplete. Thus any partial computable function on names has a total computable extension up to equality on its domain. Suppose also that a **proper c.e. union of whole components** U contains Per(T) and T is injective off U. There is no restriction on branching inside U.

**Criterion.** T is computably conjugate to application of some closed term on all of Λ iff

* T misses a point, and
* Per(T) is computably conjugate to Per(B) for some closed B.

Conjugacy here is a computable bijection on classes intertwining the actions. Its inverse is computable by search on the promised image.

### Necessity

The periodic condition follows by restriction. On a precomplete numbering two proper c.e. saturated subsets cannot cover the space. Give a waiting name the instruction, upon the first evidence of membership in either, to denote a chosen point outside that set.

Transport U by the supposed conjugacy. If the closed action F is onto, then on a fresh z the weak head computation of F z must reach z with some m ≥ 0 arguments, by the [three weak head cases](../research/approaches/A034.md#5-why-a-missed-input-exists). A binder would miss Ω and divergence would miss I. For m = 0 all points are periodic, contrary to a proper U. For m > 0,

    F(λu₁ … uₘ.F x) = F x.

For x outside the transported set both inputs lie outside since the components are whole. By injectivity x is equal to this abstraction, so has an abstraction reduct by confluence. The transported set and the proper c.e. set of classes reaching an abstraction would cover Λ, impossible.

### Sufficiency

There is a missed point outside U. Otherwise U and the range of T, both proper c.e. sets, cover M. Apply §1 to the restriction to U using the supplied periodic conjugacy. This restriction has a numbering by enumeration of U, with computable action by equality search. It is nonempty because precompleteness gives a fixed point by commanding a waiting name to denote its own image. Write V for its embedded image. We have a computable conjugacy of U to V. The complements are invariant both ways, with injective action and a missed point outside the distinguished set on each side. V contains every G-periodic class by the onto match.

We give the extension argument because global cancellation is unavailable in [A113 §2](equivariant-numberings.md#2-extension-theorem) here. Pair each literal name of either space with a waiting name of the other, alternating sides. Keep the two names of each record unchanged. As in §2, an active group has a root record with its own wait unused. Both coordinates of a member are given by a common nonnegative offset from the root in their respective actions. Retired groups agree with the prescribed conjugacy. Dovetail membership in the prescribed sets and every meeting of iterates on each side.

* Membership of a coordinate implies membership of its root on that side. For a literal root command its partner to denote the prescribed answer and retire the group. For a waiting root command it to denote a point outside the prescribed set, a contradiction. A meeting with a retired record also implies membership. Within a group unequal total offsets imply eventual periodicity and hence membership. Equal offsets already agree on both sides.
* For a meeting of two active groups, race evidence of membership of either root on that side against the equality obtained by cancelling the common power. If membership holds both roots on that side belong, and both groups can be processed separately by the preceding rule. Outside, cancellation holds by injectivity, so this race terminates. An actual cancelled equality works even if membership is discovered later.
* Name the compared roots a₁,a₂ and their partners b₁,b₂. Write S for the compared action and W for the other. We have a₁ = Sʲa₂ with j ≥ 0. If a₁ is literal, command b₁ to denote Wʲb₂ and merge into group 2. If a₁ is waiting and j > 0, command it to denote a missed point, a contradiction. For two waiting roots with j = 0 choose a point inside and one outside the prescribed set, again a contradiction. At j = 0 with a₂ literal we can exchange roles.

Any contradictory instruction would refute the actual finite evidence already found. Stop at the first such instruction in the program, so none occurs. Earlier offset equalities survive later instructions, including on the side on which an unused wait has already participated in a comparison. All meetings transfer. Equality in both directions, single steps and the presence of every literal name give the computable conjugacy.

### Why the missed point matters

In the [column example](../research/approaches/A006.md#a-concrete-shift) use one fixed anchor and **integer** heights. Each program may point to the anchor or to any column, including its own, with an integer shift. Collapse columns on any finite directed cycle of **nonzero** total shift to the anchor at all heights. Quotient by the enumerated equations. Translation by one is onto with inverse translation by minus one. Precompleteness follows by the same program ignoring its input at height zero. Distinct heights of the same starting column can meet only on a path to the anchor or a nonzero cycle. If two paths from that starting column reach a common column after different numbers of steps, the extra segment is a closed tour. It must have nonzero shift to make up the height difference. Thus the only periodic class is the anchor, and a permanently divergent column is outside it. Take U to be just the anchor. The periodic condition holds with B constant. Necessity shows there is no conjugate closed application.

## 7. Where to resume

The result concerns **ordinary proofs** with separate [finite and Lean checks](../reviews/history-link.md). The [original count](../research/problem.md) is **open**. On the two-anchor action of A006 the criterion still asks for a closed operator with exactly two fixed classes and no other periods, stronger than asking for two fixed classes alone. The construction never derives that hypothesis from the count on codes.

The first experiment tried to protect a second root by linking it to a distinct, changing history and truncating on a collision. Sections 4–5 locate the failure. A finite cutoff proves everything off the cycles even when the two proposed roots have already merged. To test a cyclic link itself, can a collision proof force a **previous** use of an optional link separating its two phases, with a strictly smaller certificate even after the optional link has fired? Stopping future prints alone cannot give that implication. Compare the [stopped-list test](stopping-printers.md#2-a-stop-on-the-first-list).
