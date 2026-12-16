# What a join at two inert inputs must keep repeating

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7776766497) · [Blocks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7777005691) · [Transmission](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7777162060) · [Checks](../reviews/inert-coverage.md)

A direct reduction between two inert substitutions already gives erasure in [Permanent cuts §7](permanent-cuts.md#7-infinite-spines-and-a-failed-shortcut). What about an arbitrary join? There is a necessary condition on **every presentation** of the answer. It gives an infinitude test directly on the operator when a fixed point has no abstraction reduct. It does not exclude all finite counts above one.

Use finite untyped λβ. A zero has no abstraction reduct. Call a term **root-active** if no reduct displays a variable, a binder, or an application with a zero operator. Work also with free variables. An expression H(t) is covered in t if in some reduct every remaining t lies inside a root-active subterm. This allows erasure. Use capture-free substitution throughout.

## 1. Statement

A walk can contract the current weak-head redex or descend to an immediate child of the current syntax tree. Open a binder at a fresh name. A segment consists of consecutive weak-head contractions without descent. The arity of an event is the number of operands on its application spine, **including** the one consumed.

Use dates starting at zero on all nodes. At a contraction of an application of date a with binder of date b, raise the operand root to at least b+1, substitute, raising each inserted root also to at least the replaced occurrence's date. Raise the result root to at least a and b+1. Other dates are retained. The event date is b before contraction. For transmission put a fresh bit on the operand and result roots at a particular event. Transport it by the same rules with union instead of maximum, sending bits already on a binder to both places too. One event leads to a later one if its bit reaches the later contracted binder. Use these labels **without resetting** at descents.

Call a list an antichain if no earlier member leads to a later one. Within a segment select events in increasing order, allowing gaps. Consider the largest possible length of an antichain of one arity, over **all** walks and segments. This supremum can be infinite.

**Join theorem.** Put I = λu.u, κ = λu v.u, Ω = (λu.u u)(λu.u u), P = Ω I and Q = Ω κ. Suppose

    H(P) = H(Q),             H(t) is uncovered in t.                       (1)

Other free parameters are allowed and stay free in this equality. In **every** expression G equal to H(P) there is an infinite walk with arbitrarily long single-arity antichains inside individual finite segments. One can impose any lower bound on all their dates. Successive selected dates differ by at most a constant independent of that lower bound and length. The arity may change from one segment to the next. In particular the supremum above is infinite. Section 4 also allows G equal to H(t) at the free variable or to H(X) for another zero X.

**Application.** Take a closed F with a closed fixed zero. Suppose F x for fresh x is uncovered in x. If **one** presentation of F x or of F A at **any** closed zero A has bounded antichain length as above, then F has countably infinitely many closed fixed classes. In fact a single closed family gives infinitely many. More generally it suffices to exclude the infinite walk with the date bounds of the theorem. No bound on the whole segment length or on unobserved reductions is assumed. The proof in §5 explains why it is enough to look at one F.

These are ordinary arguments. The ordered chain calculation, the transfer to different presentations, and the antichain argument are given below. We use the earlier finite residual comparison, the bounded-date safety argument and the fixed-point construction. Section 6 shows why ruling out such long antichains merely from finite syntax would be false.

## 2. Projecting a walk

Use the [one-sided comparison](demanded-seeds.md#3-projecting-a-prefix-of-a-head-path), with these details about descents and bits. A supplied path from S to T of ordinary β steps projects weak-head steps at S to the same steps in order at T, deleting some of them. For each step, if its head redex survives the path, the intervening reductions are inside the body, operand or trailing arguments. The same head step is present at T with the same arity. Move that step to the beginning and replay the internal reductions in the copies as needed. If the supplied path consumes the head redex, move its consumption to the beginning instead. This is a deletion. The remaining comparison in each case consists of residuals of the supplied steps.

Use this projection also to descend when the head event is retained, **without** performing the event. The pending spine agrees down to the binder. Descend to any of its arguments or to the body along the corresponding edges. Restrict the comparison there. At a displayed binder, rigid variable spine or permanent outer application (one with zero operator), the corresponding child comparisons are immediate.

Choose K ≥ 1 bounding the contracted binder dates in the supplied path and all its final node dates. Then every deleted event has date at most K. At retained events the source date is between the projected date and that date plus K, measuring both walks with their own initial zeros. Indeed the date of a contracted binder is unchanged when taking a residual across an earlier head step. The inserted copy can acquire a new prefix on a redex application, never on its immediate binder. Substitution distributes through internal steps, with both readings of the result giving the same maxima. On the target this gives the dates inherited from S. Replacing the initial target dates by zeros changes all future maxima by at most K. Equivalently use the ordered labels [(219)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#92-one-history-for-all-later-choices-of-proof) and take bracket depth.

Two further consequences matter.

1. If a retained event leads to a later event then the latter must be retained too. Start the bit at the retained step on both walks. In the comparison immediately afterwards the residuals of the interior steps have no bit on their binders. Subsequent projections keep this true for every residual. A newly marked application cannot change its old binder's bit. In particular a deleted binder cannot have received the bit.
2. Between retained events transmission holds **in both directions** across the projection, meaning that the earlier leads to the later iff the same holds at their two images. Indeed the comparison immediately after initiating the bit transports it to precisely the start marks on the target. For a step inside a copied argument this uses that a root bit stays at the root through any reduction, including a root contraction. Inside the body, reduction after substitution gives the same bits as substitution after reduction, by the union rule at replaced variables. The same squares then preserve the bit on a retained binder. Descents restrict both readings to the same child.

We also use the fact that an infinite walk has unbounded event dates. This is the bounded case of [§39](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#39-a-single-infinite-chain-and-gaps-between-its-layers), whose safety moves allow arbitrary immediate child descents. With dates bounded by d on the contracted binders, subtract node dates capped at d+1 from d+1. Each step now lowers using the contracted binder value minus one, a legal choice in that argument. This would be an infinite path from a finite safe term. Descents alone eventually run out of nodes.

## 3. Balancing the two deletions

Follow H(t), always keeping an uncovered focus. A reduct of an uncovered term stays uncovered. Among the separate body and operands of a pending spine at least one is uncovered, since otherwise their independent covering reductions would cover the whole. The same applies to a displayed binder, a rigid spine and the two children of a permanent application. Other parameters, including opened binders, are kept free.

Maintain reductions from the focus with the substitutions P and Q to a common target. In particular its head cannot reach t with any number of operands. That would equate P and Q by successive cancellation at zeros, impossible since Ω reduces only to itself and I,κ differ. Until reaching a first display, the weak-head contractions are consequently the same on both substitutions as with t free, with the same dates and bit propagation on the contracted binders.

A first display here means a binder, a variable head, or a permanent outer application. It occurs after finitely many weak-head steps. Otherwise the focus would be root-active, which would cover it. For the application case factor a reduction exposing it by [exact weak-head factorization](../research/claims/C019.md). The restricted suffix retains the outer application, and existence of a binder reduct of its operator would persist on the suffix by confluence. A permanent application stays permanent at both zero fillings, by replay with the zero occurrences marked. The displayed variable head is different from t.

Project the segment up to this display on both arms, provisionally. The numbers of events retained are equal. In detail each projected run ends at a display because the source one persists down the comparison. Neither run can have passed an earlier display. An earlier binder or variable would stop the run. An earlier permanent outer application would have to be retained from the source, since pending head steps strictly inside its operator leave the application in place. More explicitly, at a retained step whose target already has a zero operator at the outside application, the corresponding source operator must also be a zero by confluence. A first permanent application at a probe filling cannot be earlier than in the open run. Its open operator could not reach a binder, since that would survive substitution. Thus the two projected runs both end at the **first** display of the common target, and are identical.

Use just enough of these projections to continue as follows.

* At a display choose an uncovered child and descend on both sides. At a pending head event retained on both arms do the same using the aligned pending spine.
* If at least one arm deletes the head event, take the shortest positive block for which the numbers of deletions on the two arms are equal. This exists by the preceding comparison. Perform the block and continue at the new common target. A singleton consumes a deletion on both sides.

This makes an infinite walk. Each individual block is finite. A variable with no arguments could only be uncovered at the forbidden head t. The rule cannot consume head steps forever without another descent since there is a first display.

**A block of length greater than one.** Match the retained positions on the two arms in order, using the same target events. Before the end of the block one arm has strictly more retained positions at every proper nonempty prefix, since the difference changes by at most one. Orient every match from this arm to the other. Every edge is strictly forward, with at most one predecessor and one successor at each position. Thus the positions split into increasing chains, with isolated double deletions included. Both ends of each chain have date ≤ K, using the larger K for the two arms. Adjacent vertices have the same arity and their dates differ by at most K by §2.

**Each chain is an antichain for transmission.** Suppose a member leads to a later one. While the later member has an outgoing edge, move both members one edge forward. Transmission persists by §2, first going to the common walk on one arm and then back on the other. At the end, the earlier event is retained on the outgoing arm while the last event is deleted there. This contradicts item 1 of §2.

By unbounded dates, events of arbitrarily high date occur in nonsingleton blocks. On their chains both ends have low dates. An event of date h therefore has at least ⌈h/K⌉−1 predecessors and at least that many successors. These are counts within the one block. They do not arise by adding one step from each of many segments.

## 4. Lifting the chains to any presentation

The common target in §3 need not be a reduct of G. Attach a separate join

    H(X) →* J ←* G,

where X is P, Q, another closed zero, or the free variable. Supply finitely many such joins if desired. Run the same procedure in §3, projecting also onto each J. These additional projections are independent and do not need to agree in length with each other. The open head run still describes the events at X, and at a display all these descents are available.

Change just the rule at a head retained by both original arms. If any additional projection deletes it, take the event instead of descending. It is of bounded date by that projection. Otherwise descend, as before. This change leaves the unbounded dates in the nonsingleton blocks of §3.

Lift each resulting walk on J back to G via the right arm of its join. For an intended head event perform any preceding deleted events on the G side, then its retained event. For a descent at a pending redex do the same preparation and descend **before** contracting the retained redex. For a display take the deleted events needed to reach its corresponding display and descend. In each case the intervening deletions are finite. An infinite sequence of them would be an infinite walk of bounded event dates. Equivalently factor the current finite comparison at the intended stop. At a permanent application it suffices to reach the corresponding outer application with zero operator. The target cannot have consumed a permanent argument, and absence of a binder reduct reflects back by confluence along the operator comparison. Thus there is no extra descent during the lift of a block.

Take a common bound T on all date errors and deleted dates for these additional joins, summing the two arm bounds at each join. For any m and any requested height r, take an event of date greater than

    r + T + K + m K

in the walk of §3. Its chain has at least m positions on either side, all the way out to those neighbours the dates exceed r+T. These 2m+1 events survive every additional projection. In each lifted walk they have dates above r, successive differences at most K+2T, and the same arity. They are still an antichain by §2 in both directions. The walks were fixed before m and r were chosen. This proves §1, simultaneously at any given finite list of presentations.

## 5. Applying the test to one operator

Suppose F fixes a closed zero. Then F x is a zero with x free, since any binder reduct would persist. Assume F x is uncovered. Recall the [bare family and the open equations](replication-rate.md#1-calls-and-two-ways-to-use-the-input)

    L = λd q a v w b.q I,       Pₜ = λd.d L Q₀ t (d d),       Uₜ = Pₜ Pₜ,

where Q₀ is any closed normal code with Q₀ I →* F. The family is fixed for every closed t. If it is nonconstant it gives infinitely many classes by [finite range](../formal/FrontierResearch/DemandedSeeds/Collision.lean). Suppose instead it is constant at V on closed terms. We detail how the [argument of Permanent cuts §§5–6](permanent-cuts.md#5-a-cut-at-root-active-subterms) gives an expression H(x,t) with

    H(x,t) = F x   for every closed t, with x still free,
    H(A,t) uncovered in t   for A = x or any closed zero A.              (2)

The construction here only needs constancy of this family and lack of coverage. There is no assumption about the number of other fixed classes.

* Use the composition rule of §5 there. Composing two uncovered expressions, the inner one a zero, gives an uncovered expression. In particular every positive Fⁱ x is an uncovered zero. The open Uₜ is a zero directly by the head calculation there. In detail, F x reaches head x with some stack, in which case Uₜ keeps restarting, or its head computation diverges without entering x. An exposed binder at F x is excluded. If F x is just x, the bare calls may be root-active. This case has the identity action, so treat it separately below.
* When F x is not x up to β, it must show an application with a zero operator, since it is uncovered and has no binder reduct. This persists at the zero Uₜ. Thus Uₜ is not root-active. It is uncovered in t by the bare cut of that §5. Each surviving open call has a t site under no internal root-active subterm. A covering reduction would give external covers of all surviving calls. Cutting those calls at one sufficiently deep generation would give coverage of Fⁱ x.
* Cut a collision of two different normal tags at a common positive generation bound. The surviving call sites on opposite sides are disjoint because the halves are normal. The resulting expression M satisfies M(x,V) = Fᵖ x = M(V,x) openly for some p ≥ 1. In a join of M(x,V) with the literal Fᵖ x, track V on the first side and the inner Fᵖ⁻¹ x on the second. Neither can supply a binder. No closed V site can contain a surviving inner copy since the latter needs x. Replace the outside V sites by s and put a separate argument at every surviving inner copy. Recurse inside those copies. This is exactly the finite tree in [§6 there](permanent-cuts.md#6-which-changes-must-already-be-possible-in-one-f), with node expressions C satisfying C(x,…,x,V) = F x. At x = V the tree computes M(V,s) = Fᵖ s.
* Some C is uncovered in s. Otherwise compose their covering reducts to cover Fᵖ s. It stays uncovered on filling the other arguments with any zeros independent of s. Indeed restore these arguments as separate names through an alleged covering reduction. Any exterior root-active cover either stays root-active or can reduce to a restored name, erasing the s there. A binder, any other variable head or an application with zero operator would survive restoration of the zero arguments, contradicting root activity. This gives the required contradiction before filling. Now use H(x,t) = C(x,…,x,Uₜ). The composition rule proves (2).

For F x = x openly there is no need to use (2) or the bare family. Every closed class is fixed, giving the conclusion directly. Thus in the remaining case (2) and §4 force the antichains in §1 on every presentation in the application. This proves the infinitude test including the case where no upper bound on the other fixed classes is given. In contrapositive form, at finite fixed count a single bounded presentation forces coverage. By [the factorization there](permanent-cuts.md#5-a-cut-at-root-active-subterms) the whole fixed count then passes to a finite simultaneous system of root-active bodies, possibly with local arguments.

**Where the strength lies.** On H(t) itself every intermediate focus of the constructed walk is uncovered in t. At each balanced cut the two probe specializations of that focus are equal. Each matched pair inside a block also has equal head binder and operand classes individually at the **opposite** substitutions, by projection onto the same event. These constraints concern the actual join. The lifted date and width statement for G alone is weaker and says nothing about a free t in G.

In particular one should not count the width test by itself as an independent improvement over all earlier tests on F. Under the assumptions for (2), [Permanent cuts §6](permanent-cuts.md#6-which-changes-must-already-be-possible-in-one-f) already forces generation of arbitrary closed subterms up to reduction. Applying that to the program in §6 below and lifting a walk explains the possibility of merely finding long antichains in unrelated code. For that lift, one can descend to a specified subterm of a reduct by lifting an arbitrary syntax path. At an application its outer contraction might occur on the supplied path, so first factor to the point after the last necessary root contraction and then restrict to the desired child. At a binder expose it first. This uses only finitely many steps before reaching the selected computation, and high dates and incomparability transfer there by §2. The new restriction for (1) starts with **two** inert tests and keeps the long chains on one walk carrying the uncovered input with a fixed matching. It does not require arbitrary inputs to have a common answer.

## 6. Two controls

**A failed passive list.** Try to make the list advance by emitting a permanent Ω at every step. For fixed closed p and g set

    D = λd y t.Ω(d d p ((d d y g) t)),   H(y,t) = D D y t,   B(y) = H(y,g).
    H(y,t) →* Ω(H(p,B(y) t)).

This B is injective. Take a smallest common reduct at unequal inputs, measuring syntax nodes. Strip its initial Ω layers by exact weak-head factorization. The pending calls before the three contractions have operators with binder reducts and cannot equal an exposed layer at that endpoint. Thus both paths expose the same number h. At h > 0 the last operand of each pending call is the updated tail up to reduction. Its h-th item, counting the outermost added application as the first, comes from B at the original input. All the applications in this tail have zero operators by the displayed unfolding. This gives a smaller common reduct. At h = 0 the pending arities must agree. Stops of arity three or two preserve the original input as the penultimate argument. At arity one, in the operator body Ω(H(p,B(y) t)) with t free the unique t remains the operand of a reduct of B(y). To see this, subsequent head blocks in H use the tail exactly once and every earlier tail application persists. Equivalently mark B(y) t as a zero. It cannot act as a binder and the tail variable remains through each full or partial block by factorization. The common body then gives a smaller common reduct of the two B terms. Thus the proposed input identification fails already at a single link.

**Long antichains do occur.** Use fresh names and

    D = λd g l r v.l (r (Ω (d d g (λu.l (g u)) (λu.g (r u)) v))),
    R(v) = D D I I I v.

Follow the head run to Ω with one permanent argument. Descend to that argument and repeat. At turn n starting with n = 0 the two stored functions contain the preceding n supplied copies of g in opposite orders. At each new turn the two new functions append and prepend respectively the current g. Each stored function acts by identity wrappers on one argument. Select just the applications of the stored g's. Their dates are

    2,3,…,n+1,n+1,…,3,2

with the empty list at n = 0. Indeed the initial half binder has date 0, each successive half comes from the preceding self argument with date increased by one. The g binder at that turn receives the half's result prefix raising it by one, and the root of the supplied identity is raised by one more. Each copy in a stored function retains that date since further changes are at the root of the enclosing function. Each selected application has one operand. Its bit passes to the root of the remaining argument, always an application before any later selected step. It stays on the exterior result or application spine and never enters another selected binder. Thus this is an antichain. Even the central portions at arbitrarily high dates have bounded consecutive differences.

Yet R keeps P and Q apart. The only reductions of D are stuttering Ω steps. Unfolding one turn and normalizing the new identity functions gives Ω(R(v)). The sequence Ωⁱ(R(v)) is cofinal for v = P,Q, since one turn extends a complete development, with v also reducing only to itself. If R(P) = R(Q), take a common endpoint Ωⁱ(R(P)). Along the Q path use the same peeling argument. Before commitment of each layer the pending operator reaches a binder. After the i layers the literal target has pending arity five. The only such stop is the start of that turn. After the five initial contractions the remaining stored functions and identities all run with a single operand before exposing Ω. At the five-argument stop the final operand is still Q, which cannot reach P. This proves separation on the two probes. The same argument works pairwise on closed normal inputs.

The date and independence conditions alone thus do not give a contradiction. In the actual obstruction each adjacency also comes from the **same pair of finite reductions**, with the matching of its full pending arguments. Can that one pair support unbounded antichains with both ends deleted on opposite arms? We do not know whether (1) is possible. Even excluding (1) would leave the root-active systems and the remaining general case of [TLCA 25](../research/problem.md) open.
