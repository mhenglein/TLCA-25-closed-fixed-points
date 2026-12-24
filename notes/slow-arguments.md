# Many copies of one starting term or many expensive starts?

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825435448) · [Periodic labels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825557757) · [Separation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825590374) · [Holding copies](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825611557) · [Weights](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825710295) · [Control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825949009) · [Review and reproduction](../reviews/slow-arguments.md)

Suppose a fixed term can be read in two ways. Each reading identifies actual subterms carrying a changed state. Replacing those subterms by the input names gives back the open expression defining the operator. The number of disjoint ways of doing this can grow exponentially **at one layer**. This still leaves a question about their origins.

* If one solution answers arbitrarily large delays, every prescribed cone admits a single forward history with disjoint readings whose new members are arbitrarily expensive to compare to **all** the older members. The original spellings can be kept exactly, even when many copies are made and some of them later supply a binder.
* A bound in the other direction, on even one choice in every reading, can give a closed injection of all closed β-classes into solutions. The bound need only hold on average around each relevant cycle for a version that also gives all finite periods. There is a version using arbitrary positive depths.
* In [§5](#5-infinite-alternatives-at-one-class) there are 2ⁿ genuine disjoint readings after at most 10n parallel rounds. Yet the relevant children all come from **one** spelling. Two dummy arguments suffice for the injection, including for all finite periods at once.

These are ordinary arguments in finite untyped λβ. We use a specific state hypothesis from [Carried arguments](carried-arguments.md). We have no general bound on the number or cost of origins, and [TLCA 25](../research/problem.md) remains open.

## 1. The two measurements

Use = for β and ≡ for equality of finite syntax up to renaming. A cone of R consists of its forward reducts, including R itself. Use

    d(Y,R) = least number of parallel rounds from Y to any reduct of R.

This is finite for β-equal terms. One round can work under binders and in the body and operand of a contracted redex. It cannot contract a redex newly made by that contraction. By the [parallel rectangle](../formal/FrontierResearch/Directed/Budget.lean) and confluence,

    d(Y′,R) ≤ d(Y,R)                 for Y →* Y′,
    d(Y,R) ≤ d(Y,Z) + d(Z,R).                                              (1)

The first inequality is about advancing the **first** argument. The second follows by continuing the join with Z using the rectangle. In particular it is safe to start the second comparison at any further reduct of Z.

Use the hypotheses of [Carried §1](carried-arguments.md#1-terms-and-counts). For clarity, A is fixed under F, L_A(s) = A s, and for some positive e the open equation and selected body are

    Fᵉ z s = λa.P(s,a,z v₁,…,z vₕ,z),
    E(s,a,x₁,…,xₕ) = P(s,a,x₁,…,xₕ,A).                                    (2)

The vᵢ are distinct normal non-abstractions with free names exactly a,s, pairwise incomparable as subtrees. In the open E some xᵢ is needed, meaning it occurs in every reduct. In no reduct is any live xᵢ applied. A site is live if giving that one occurrence its own name makes the name needed. There is a protected presentation λa.E, meaning each s in its body lies in a normal non-abstraction with exactly a,s free in isolation. For example, a s works. A lambda that may later be supplied an operand does not serve as a protecting piece.

At any representative λa.R of L_A(s) a **group** consists of disjoint positions in R containing literal Y(vᵢ), with Y(s) = L_A(s) and no other name free in Y. The spelling Y may vary by position. Opening those positions to xᵢ must give E in open β, with s,a free. Tests of different groups are separate. We use live positions in each group's own opening, discarding the others. Several groups are disjoint if their combined list of positions is disjoint.

Three facts from [Carried §§2-4](carried-arguments.md#2-keeping-the-state-fixed-at-an-actual-position) are important here.

1. A group can be followed and pruned through any reduction of the actual term. The live descendants stay at that layer and are specialized reducts of the previous Y(s) at the **same** word. A step crossing the boundary by using the site as a binder would require a live applied input. A copy about to do that has already been pruned. Several disjoint groups can be followed on the same path.
2. When s is needed and L_A(s) does not normalize, two sites cannot overlap properly if each generic spelling is protected under its own binder or is D s for closed D. Inside a protected site every s lies in a normal piece mentioning that binder. A proper candidate containing s is normal or uses an extra free name. At equal positions the state words and the generic spellings agree literally. These facts use the fresh binder, rigidity of the words and their incomparability.
3. Write Wₖ for the delayed solution of [Finite sites §1](finite-sites.md#1-a-literal-restart-after-a-chosen-delay). If Wₖ=A then L_A needs s and does not normalize. For K=k+3 the price construction of [Carried §3](carried-arguments.md#3-a-price-for-all-the-children-of-one-opening) applies. Every cone of L_A has a priced term. From price q after j parallel rounds some further reduct has price q+j. A priced abstraction is protected and supplies a group with **every** child priced q−K. A priced non-abstraction is pending, of form D s with D closed. The price is a certificate on one spelling. It may be lost on advancing that spelling.

## 2. Keeping earlier children literally unchanged

**Holding lemma.** Start with any finite family of disjoint groups in λa.R, pruned to live positions in their own openings. Follow and prune them on any finite path to T. There is a second path from λa.R to T₀ identical at the endpoint **outside** the retained positions. Each retained position in T₀ has its literal original filling, including the same word. Moreover T₀ →* T by just the withheld work. The retained groups still give their separate open equations at T₀.

To see this, record the original and current subterms at every tracked position. Current is a reduct of original. In the second path do no work inside the tracked positions. On an exterior step use the same contraction. Freshness of local binders means that substitution across a tracked position copies or erases a whole term. Even after earlier interior work, we may make several copies with independent records. At any pruning decision reduce **only** the dropped copies to their current contents by the postponed paths, then remove their records. A later contraction there is ordinary exterior work. This covers the case in which a dropped copy is immediately used as a binder. Steps not involving any record remain unchanged. This proves the statement by induction, using ordinary single contractions to describe the path. The pruning choices are those on the first path. Each retained group has the same opening modulo work inside *other* disjoint positions, and those changes preserve β. The same argument works with a private name at any retained position of that opening. Its need, and hence liveness, is unchanged. In particular the lemma needs no assertion that an earlier open term is a forward reduct of a later one.

**Separation theorem.** Suppose (2) holds at A and Wₖ=A for unbounded k. Start in any cone of L_A. We may prescribe a finite disjoint family of live-pruned groups already present at an abstraction in that cone, including its literal spellings. For any sequence of positive budgets b₁,b₂,… we can continue along a single path, in finite stages. At stage n retain the earlier groups and add a disjoint group. For each new generic Y and **each** earlier generic Z at its original spelling, we have

    d(Y,Z′) ≥ bₙ     for every Z →* Z′.                                     (3)

At every finite stage the groups occupy the **same term**. A family may change its number of sites through copying and pruning. Each surviving old position still holds the original term of its lineage. Every initially live site keeps at least one such descendant. The choices can be made for each finite stage, without a limit term or a uniform effectiveness claim.

Here is one extension step. Denote the current actual term by R and the earlier generic spellings by Z. If necessary first start at an abstraction in the prescribed cone. This exists by (2) and confluence. On a trial path from R prepare every old site below its own first binder with its protected form. Work at the indicated word. Call the resulting whole target S. Take

    c ≥ max_Z d(Z,S)

with Z the spelling **before** preparation. For the empty family take c=0. We can also include any finite list of other terms of class L_A in this maximum. Choose k with Wₖ=A and K=k+3 ≥ c+bₙ.

Minimize the price q among terms T in the cone of S. There is such a term by fact 3, with no need for a bound on the number of groups. Since S begins with a lambda, its minimizing T has a new group, and every child Y has price q−K. For each such child,

    d(Y,S) ≥ K.                                                            (4)

Indeed a faster comparison gives a path from Y to a reduct of S. Propagate the price to a further reduct there. This would give a price strictly below q in the same cone. This step starts with a **generic child as an entire term**. No insertion of S under another binder is needed. By (1),

    K ≤ d(Y,S) ≤ d(Y,Z′) + d(Z′,S) ≤ d(Y,Z′) + c.

The old groups at T still have protected children. A proper overlap is impossible by fact 2. Equality of positions would give a new Y identical to a reduct of an old Z, contradicting (3). Thus the new group is disjoint. Apply the holding lemma to the old groups on the **combined** trial path R →* S →* T. Its endpoint T₀ has the new group with exactly the same Y and the old groups with their original spellings. The new opening still equals E since it changed only by β at the other positions. This finishes the step. Only membership in the original cone is required at the next stage. We do not claim T₀ is in the cone of S.

Consequently no fixed finite collection of sources of class L_A can explain all these children even if the sources may be reduced arbitrarily and there is a bounded cost of comparison to some such reduct. The additional finite list in the proof can be chosen *after* seeing all the earlier stages. The argument concerns actual origins modulo a one-sided bound. It does not bound the number of subterms created by a finite program.

## 3. A map that preserves periods

Use the pure case, with a protected presentation of E independent of A,

    F = λz s a.E(s,a,z v₁,…,z vₕ).                                         (5)

Keep the same hypotheses on words, need, protection and live applications in E. In particular we still allow applied dead copies. Let h be **any** closed term, whose action on closed β-classes we write t ↦ h t. Let k≥0, K=k+1. Define

    D = λu₁…uₖ d r s a.E(s,a,d Iᵏ d (h r) v₁,…,d Iᵏ d (h r) vₕ),
    U(t) = D Iᵏ D t.                                                      (6)

Here the u's are unused, I is identity and Iᵏ denotes k operands. An ordinary head calculation gives

    U(t) = F(U(h t)).                                                     (7)

A class fixed by some positive power is called periodic. For a periodic t, the image U(t) is periodic since iterating (7) gives U(t)=Fⁿ(U(hⁿ t)). Every function is injective on its periodic classes. For example, take a common multiple of the two periods and apply that power less one to the asserted equality of the images. Thus in every periodic orbit of F a value B has a **unique periodic predecessor** A, meaning F A=B. As t is advanced by h, the images go round their orbit backwards. The length may so far have decreased.

### Predecessor groups

Write L_B(s)=B s. On the orbit replace the fixed equation by

    L_B(s) = λa.E(s,a,L_A(v₁),…,L_A(vₕ)),        F A=B.                     (8)

At B a group means a group giving E as above, now with the child equation Y(s)=L_A(s). All classes here have abstraction reducts by (5). Equality at the free state implies equality of the corresponding closed classes. This uses the calculation λs.(λw.M) s = λw.M after exposing the binder on each side. No η rule is required.

No L_B(s) on a periodic orbit has a normal form. If one did, by (8) and the live position rule a surviving specialized child would have a normal form as a **proper subtree** of that normal form. Rigidity gives a generic normal form for L_A(s) of at most the child's size. This would strictly decrease the size at every edge of a finite cycle. We shall only have to consider orbits where **every** L_B needs s. Once this holds, the first-layer barrier and recovery in §1 apply even across different orbits. Call such an orbit relevant if at some B it admits **two disjoint groups** on one spelling. The word relevant below includes the need condition.

### Testing for a short return

For each relevant orbit choose a nonempty family of protected target spellings R of its L_B, with a nonnegative integer weight p(R). There can be many spellings per class and some classes can be omitted. Test the following finite trees.

* The root is any actual reduct of any target R.
* At a protected abstraction choose one predecessor group. Record each child at its **generic** spelling Y(s). Continue at every such child. Stop at a non-abstraction of form D₀ s with D₀ closed.
* Every vertex has the indicated class, and every group uses live positions in its own opening. Only complete finite choices of these kinds are tested. A proposed tree in which some required choice is impossible is not a tree in this test.

Require in **every** such tree a vertex at depth j>0 with spelling Y and some target S for that vertex's class such that

    d(Y,S) + p(S) < jK + p(R).                                            (9)

A vertex whose class has no target cannot serve as this witness. The requirement is existential within each tree, including a minimum-price tree. We do not need a target for every descended child. There is no requirement that all paths come back cheaply. The vertex, target and depth may vary with the whole tree. For (9) one K must work over all the relevant orbits.

**Periodic injection theorem.** Under this test, the closed map λt.U(t) is injective on the periodic classes of h. It carries a cycle of exact period n to one of exact period n in reverse order. In particular h=I gives an injection of the entire closed quotient into the fixed classes. For that conclusion only the fixed orbits need to satisfy the test.

We give the two ingredients of the proof separately.

### Price certificates around one cycle

Fix a periodic label t and use its whole finite orbit of **classes**. At each output class B admit all labels w in these input classes with U(w)=B. All spellings β-equal to an admitted label of B are allowed there. In a pending expression at B take

    (λu₁…uⱼ d r s a.M) Iʲ D′ w s,       0≤j≤k,      age k−j,

where M is any actual reduct of the defining body in (6) under d,r,s,a, and D′ any reduct of D. These are terms of class L_B(s). Take all those of age zero as initial. There are initial terms for every class on this orbit.

Before d fires, the distinguished regions in M are variable-headed d Iᵏ d q vᵢ, where h r →* q. Internal work in q can include r, even to the point of losing that name. Otherwise the whole region moves as one item, since d cannot supply a binder. Thus opening these regions at the corresponding xᵢ projects M to an actual reduct of E. This applies before pruning dead positions. The operand D′ still has its full binder prefix.

Each parallel round with dummy binders left spends at most one of them. At age k a round firing d substitutes its current operand D′′ **after** the parallel work below that contraction. Immediately take the two further steps consuming r and s, with w′ the actual label then supplied. Each surviving child is

    D′′ Iᵏ D′′ q[w′/r] vᵢ.

Here q[w′/r] = h w in β. This is a permitted label of A, the predecessor of B, by (7). Thus before specializing, every such child is initial at A. The resulting exterior is protected because the body on opening was a reduct of E and the added state occurrences are in vᵢ. Prune dead positions. This is the release after K paid rounds, with the last two head steps taken as further work.

Use [Carried §3](carried-arguments.md#3-a-price-for-all-the-children-of-one-opening) simultaneously at all vertices of this output orbit. A pending term of age i costs any q≥i. A protected term with one predecessor group costs q≥K if every retained generic child costs q−K at **its own class**. This is well-founded induction on q, regardless of cycle length. For one parallel step the preceding release calculation handles the pending case. In the group case follow the group, apply induction at each new child and advance them independently under the rigid words. Thus price q propagates to q+1 up to further reduction. The rectangle gives propagation by any number of rounds. It follows that every cone on this orbit contains a priced representative, by joining its root with an initial term at the same class. Each priced term uses s, by induction down a nonempty group to a pending term. Hence each L_B needs s.

If this orbit is relevant, minimize q+p(R) over all the targets R and their priced reducts. The resulting certificate is a finite tree of the required kind. Leaves are pending and each interior edge reduces q by K. A vertex at depth j has price q−jK. Comparing it in d(Y,S) rounds to a reduct of S and propagating gives a price at most q−jK+d(Y,S) on that target cone. Minimality gives

    d(Y,S) + p(S) ≥ jK + p(R)

for **every** vertex and every target of its class. By (9) there must be at least one such pair in this particular tree where the reverse strict inequality holds, a contradiction. Thus none of the images of periodic labels can belong to a relevant orbit. There is no maximum on the number of groups in this proof. The minimum is taken over a nonempty set of natural numbers.

### Why a label collision forces two groups

Suppose U(t)=U(u) for two inequivalent periodic labels. Their respective advances h t and h u are still inequivalent, and U(h t)=U(h u) by uniqueness of periodic predecessors. Work at free s. Among all joins of the two generic terms from any pair of simultaneous iterates of these labels choose a common reduct W of least node count. Rename that pair t,u. All comparisons stay on the same output orbit.

The spine classification of [Carried §6](carried-arguments.md#6-from-an-open-bound-to-a-closed-injection) is unchanged, with one modification to the bodies. The numbers of operands are j+3 in the pending row, then two, one and zero as d,r,s are consumed. This follows by inspecting one ordinary contraction. Interior steps keep all unconsumed outer binders. At length two the penultimate operand is still a reduct of the original label, even when r has been erased inside the binder. Thus lengths at least two in W are impossible. At length one the s binder is about to take a free variable, and at length zero the root is λa. In both cases read the common body with s,a free. This is a representative for (8).

On the arm from U(t) s keep a group of true reducts from U(h t) s, specialized at their words. To justify the **direction** here, at d supply the two operand copies are actual reducts of D. At the later consumption of r let t′ be the reduct of t actually supplied. Work under r can be replayed after substituting t′ throughout. In particular

    h t →* h t′ →* q[t′/r]        when h r →* q.

So one can start separately at D Iᵏ D (h t) s, advance both copies and its label, and specialize at the word. For the exterior body also replay any intervening work under r at t′. This is ordinary compatibility of reduction with substitution. After this replay use the live group rule on the whole specialized path, including all further work before or after supplying s. The outer s is a variable. The same argument on the other arm has h u. Only the label **operand on the outer spine** was used in the length comparison.

Each retained child's generic spelling is pending in the broad sense D₀ s or is protected at its first binder. Indeed apply the same spine classification to that child's own actual path, using the release and group argument when its s has fired. A proper overlap is impossible. If the two groups meet at a position C, they give

    U(h t) s →* Y(s),        U(h u) s →* Z(s),        C ≡ Y(vᵢ) ≡ Z(vⱼ).

Literal recovery gives Y(s) ≡ Z(s). These two paths give a smaller join for the advanced label pair. The position was proper and the generic spelling is smaller than the specialized one. This contradicts minimality. No path from W to that generic spelling is used. Thus there are two disjoint groups at this B, which would make the orbit relevant. This contradicts the price argument and proves injectivity. Conversely labels in one β-class give equal outputs by congruence.

For a periodic t, if Fⁿ fixes U(t), then Fⁿ has equal values at U(t) and U(hⁿ t) by (7). Cancel on periodic classes and use injectivity to obtain hⁿ t=t. The converse follows directly from (7). This proves the exact-period claim.

**One h for all periods.** For example encode (p,i,t), p≥1 and 0≤i<p, by nested Church pairs with the first two entries Church numerals. Let h leave p,t unchanged and advance i modulo p. Increment, equality on numerals and the conditional give one closed term. This uses no test on t. For explicit arithmetic take successor S(n)=λf x.f (n f x), zero test n (λu.false) true, predecessor as the first projection after n iterations of (u,v) ↦ (v,S(v)) on (0,0), and truncated difference by iterating predecessor. Test equality by both zero differences. Choosing 0 at S(i)=p and S(i) otherwise gives the stated update. Projections recover all three entries by β, so these labels have exact period p and different payload classes give disjoint cycles. With the theorem this yields a closed family of disjoint cycles for F with arbitrary payloads of **every** positive period. No normality of a payload is needed.

## 4. Bounds that suffice

### Return along one edge at a time

In a relevant orbit take one protected target R_B per class. A group is tested here when each generic child is protected or has form D₀ s with D₀ closed. This is automatic for groups in a price certificate. Suppose in each reduct of R_B each such group contains **some one** child Y with

    d(Y,R_A) ≤ c_B,       where F A=B.

If ∑ c_B < K times the orbit length, this orbit cannot be an image orbit in §3. Indeed at each target separately take the minimum reachable price q_B. The group in that certificate gives q_A ≤ q_B − K + c_B, and summing is impossible. Thus a common strict upper bound K on these averages suffices for injection over the relevant orbits. This argument uses the separate minima, without requiring an integer choice of weights in (9). With a uniform strict bound c_B<K one may just use (9) with weight zero and j=1.

If there is a finite maximum on the number of disjoint groups at a class, take a maximizing target with the sites prepared under their own first binder. Any tested group on a reduct must meet some prepared descendant, hence agree there by recovery. The finitely many preparations for the **whole orbit** may be made independently before choosing the c_B. Bound the costs to R_A from the finitely many original generic children at R_B. By (1) this works on their descendants.

### A bound using just the open expression

Here is a way to test a shared finite source list even if the number of groups is infinite. Work first with the live application hypothesis alone. Choose a protected reduct E₀ of the open E. In a reduct of E₀, for a periodic input A from an orbit where every state is needed, call the following an **alternative**. Take a group of actual positions Y(vᵢ), with Y(s)=L_A(s). At them insert xᵢ and at the original free xᵢ insert A vᵢ. The required result is E in open β. The positions must be disjoint and cannot contain the original letters. We can prune dead positions in the restored opening.

There is an alternative for A somewhere in this cone exactly when B=F A admits two disjoint groups. Indeed an alternative and the original inputs give two groups after restoration. Conversely open one of two disjoint groups at B and join to E₀. Restore the original letters to A at their words along this open path. The other group survives on the restored arm and remains present at the open endpoint. Its sites contain only s,a free and began disjoint from the letters. A letter cannot absorb an old site, and a surviving site never takes a free letter inside it. This is the one-edge version of [Carried §5](carried-arguments.md#5-how-many-alternatives-the-open-body-must-carry).

For the next two conclusions impose the [extra restriction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7826024809) that **no** reduct of E₀ applies an original xᵢ, even at a dead position. We may take E₀ in any cone with this property.

**Finite sources.** Suppose there is a finite list of generic terms such that every alternative in the chosen cone has at least one member Y(s) which is a **forward reduct** of a term on the list. Then all sufficiently large k give the periodic injection of §3, regardless of how many alternatives there are.

A listed term Z that covers a member for A satisfies Z(s)=Y(s)=A s at the free s. Hence λs.Z(s)=A by the binder calculation after (8), since A is periodic. Thus each listed term can cover at most one input class. Terms covering nothing may be dropped. So only finitely many periodic orbits can be relevant, each of finite length. In each, fix one protected generic spelling Z_A of L_A for every class. At B take as R_B the term λa.E₀ with all original xᵢ filled by Z_A(vᵢ). Each reduct projects to a reduct of E₀, with **all** surviving original places occupied by independently advanced Z_A at the corresponding words. This holds by ordinary one-step induction because none of those places can act as a binder. All such sites are still protected under their own first binders.

For any tested group, a meeting with one of these places gives equality of generic spellings by §1. If there is no meeting, the group is an alternative in the projected open term. To check the equation just restore the original places by A vᵢ instead of those advanced Z_A(vᵢ). Each change is by β away from the positions being opened. Thus at least one child comes from Z_A or from a listed term of its class. After all R_A have been chosen, take c_B bounding the finitely many one-sided costs from those sources to R_A. For each child chosen this way from a source Z, equation (1) gives d(Y,R_A) ≤ d(Z,R_A) ≤ c_B. Taking K above these finitely many bounds proves the claim.

**Slow alternatives in the open term itself.** Under the same extra restriction, if Wₖ=A at unbounded k in the pure case, then starting in any cone of E₀ there are successive disjoint alternatives for A satisfying (3) in the open terms themselves. The earlier literal spellings can again be held. This conclusion does not assume the finite list.

For detail, at the current reduct of E₀ take any earlier alternatives under consideration. Prepare their sites by interior work, possible also before restoration since the sites are free of xᵢ. Restore all original xᵢ by a chosen protected Z_A at their words to make the target S under λa. Include Z_A among the old sources when choosing c in §2. The trial path starting at S projects to the open path at **every** original site, even if dead. The expensive group misses all surviving original sites by the first-layer barrier and (4). It therefore exists in this projection with its actual Y, and the opening equation follows as in the preceding paragraph. Apply holding to the earlier alternatives on the open path including their preparation. The live tracking is justified by restoring the original letter positions on that path and following the earlier groups there. The held interiors use only s,a, so their postponements and any catch-up steps are the same in the open term. The resulting endpoint is still a forward reduct of the open starting term. This proves the assertion by induction on the number of stages.

This last projection is stronger than opening a representative and joining afterwards. Work on the second arm of a join can advance an expensive spelling and lose its lower bound. The condition on **all** original occurrences was used here and in the finite-source test. It was not used in §§2-3.

## 5. Infinite alternatives at one class

Here is an example where neither a finite maximum at the exceptional class nor a bound on the total number of alternatives is possible. Take the one word v=a s and a new binder c. Define

    P = λp q z w u.p p q z z ((p p q z w (q p q z)) u),
    Q = λp q z.(p p q z z (q p q z)) (q p q z),
    H(z,w,t) = P P Q z w t,       G(z) = Q P Q z,       J(z,w) = H(z,w,G(z)).

The two calculations on free letters are

    H(z,w,t) →⁵ H(z,z,J(z,w) t),            G(z) →³ J(z,z) G(z).             (10)

Call the first operation a front and the second a back. This is a homogeneous version of the [two-ended list construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7eb71ed61b0afbcdc5c53d0781356755fc48c89d/notes/finite-without-return.md). There are no indices, decisions or varying print instructions here.

Put

    g = λd s a c.J(c(d d v),c(d d v)),         B = g g,
    E(s,a,x) = λc.J(c(B v),c x),               F = λz s a.E(s,a,z v),
    R₁(s) = λa c.J(c(B v),c(B v)).

Both B s and F B s reach R₁(s) in two head steps. The equality of the closed B and F B also holds by their calculations under the s binder.

### The input stays live

For J(z,w) with z,w free, use simultaneous waves expanding every current H by a front and each G by a back. More explicitly the argument t in a node H(z,u,t), u either z or w, is built from other such nodes, G and ordinary application. Recurse on t before the front. On a standalone application of nodes recurse on both operands. On G take the back. This grammar begins at J, is preserved and keeps exactly one w. In these finished expressions every redex is an initial P P or Q P inside one of the designated heads. P,Q are normal and the standalone applications have applied expressions as their operators. Each wave extends full parallel development of the preceding term, by finishing the remaining supplies at those heads. Different subcalls can be worked before the outer front. Thus these waves are cofinal. For a path of n parallel rounds, the first target reaches the first development by the triangle property, then the first wave. Push the remaining n−1 rounds across this path by the rectangle and use induction. In particular no reduct loses w. The head of H never exposes a binder, by its infinite weak-head reduction in (10) and weak-head normalization for terms with an abstraction reduct.

While working below λc the terms c(B v),c x can be tracked as whole fields. Their head c is a permanent variable, with the operand unaltered except for interior work. Thus arbitrary paths project to the skeleton with letters z,w. No original x is applied and E needs x. It is protected. The same proof works with a letter x in **both** fields in λc.J(c x,c x). That auxiliary open body has B as a fixed value in (8). Apply the age-zero price argument to B s with K=1. Pending terms are g′ g′′ s for arbitrary reducts of g. The d d v are inert until d is supplied. At that contraction the operand after internal work goes into both positions of each retained child. Supply s, obtaining a protected exterior and initial children g′′′ g′′′ v. This is the release rule, hence L_B needs s. Nonnormality follows from (8).

### Genuine exponential width at one layer

From J(z,w) a back and a front, or two fronts, yield respectively

    H(z,z,J(z,w) (J(z,z) G(z))),
    H(z,z,J(z,z) (J(z,w) G(z))).

The endpoints agree literally when w=z. A single w has a choice of two disjoint places in this very same expression. Repeat at **both** displayed J children at every stage with the same choice of shape independent of where w is to go. After n stages we have 2ⁿ disjoint positions in one all-z term, and putting w at any chosen one yields a reduct of J(z,w). The bound is 10n parallel rounds because different children at one stage can be advanced together.

Now let z=c(B v) and w=c x. In the all-z term under λa c each of the 2ⁿ indicated B v arguments alone gives a group at B. To see the alternatives directly in open E, use one of the readings with x in place. Restoring x by B v and opening any of the other 2ⁿ−1 positions yields another reduct of E. This proves the two unbounded counts without counting dead or merely potential copies.

### Why only one origin matters

Use E₀ under λc with each background B v advanced to R₁(v). Every s is in a c R₁(v) field. In every reduct still under λc, every s lies inside a surviving field c Y(v), with R₁(s) →* Y(s). This follows without imposing finished head forms. At a partial application of P or Q track each field as one marked variable. A reduction inside its argument advances a true spelling by rigidity. An exterior step cannot use the c head as a lambda and only copies or erases whole fields. For example in contracting (λu.M) N outside fields, u is fresh for s,a,c. A marked field already in M is unchanged by the substitution for u. A marked field in N is inserted whole at each surviving u. This follows by induction on M, renaming any crossed binder first. A contraction at a field as operator is impossible since c is free under the comparison. Interior contractions can of course use binders within the field. These cases prove the invariant by one-step induction, including under any remaining binders of the combinators.

Positions are tested below the first λa, hence in the expression starting with λc. An eligible alternative Y₀(v) for a periodic input needing the state must contain an s. Strictly inside one field argument it is impossible by the protection at the first binder of Y. If it properly contains the argument, it contains the c head. It therefore has c free when isolated, unless it is the **whole** λc body including its binder. That whole term has exactly one initial binder before the divergent H. But an input from a periodic orbit applied to v must have at least two, by the displayed F and its periodic predecessor. These properties persist under β by confluence. This excludes even partial H fragments that can by themselves reduce to lambdas. Thus the site is exactly the argument of a field, and literal recovery gives Y₀(s) ≡ Y(s), a reduct of R₁(s). In particular the input class is B. There is just the one possible relevant orbit.

Take R₂(s) to be R₁(s) with all three B v arguments advanced to R₁(v). The same field argument at R₂ shows **every** eligible child there comes from R₁(s), including at arbitrary later reducts. Advancing the three fields in parallel takes just two rounds from R₁(s). Thus for every such child Y,

    d(Y,R₂) ≤ d(R₁,R₂) ≤ 2.

The target arm may have to perform arbitrarily many steps. It is the **other** arm whose bound is two, as guaranteed by the rectangle. This proves (9) with j=1, p=0, K=3, and gives the claimed map (6) at k=2 for every h. The exponential width in (10) by itself puts no lower bound on this one-sided cost.

## 6. Remaining gap

The necessary condition (3) is a constraint on **all** members of new groups, simultaneous with all earlier groups. The finite-source test can succeed despite unrestricted replication of those sources. An arbitrary computation in the open body can also generate newly assembled terms at successive stages. Neither finiteness of the body nor the state hypothesis gives a bound on the number of such births by this argument. For an operator outside (2), even the first-layer exclusion of nested readings needs another argument.
