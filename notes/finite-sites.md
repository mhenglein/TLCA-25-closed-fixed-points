# Arbitrarily many readings of one application

17 December 2026 · [Initial question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7816830310) · [Groups](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7816881355) · [Prices](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7817095018) · [Lean](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7817199256) · [Provenance](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7817647022) · [Splittings](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7817732938) · [Review and reproduction](../reviews/finite-sites.md)

Work in finite untyped λβ. Suppose F is closed and F z at a fresh variable has no weak head normal form and **needs** z, that is, no reduct loses it. These are the hypotheses throughout. They follow in the finite case above one if F takes even one zero value. A zero is a term with no abstraction reduct. Two different fixed values prevent losing z. An abstraction would persist on substitution of the zero-producing input, impossible by confluence. A variable head instead gives infinitely many fixed points by [C002](../research/claims/C002.md).

**Infinitude test.** For example, suppose in every reduct of F z some z occurs with at most 40 application ancestors. There need be no upper bound on the number or depth of the other z's, on intervening binders or on computation time. Then the explicit closed solutions in §1 have infinite range. In fact each class occurs only finitely often. This includes the [transposition](background-calls.md#a-one-level-cover-of-size-nine), where route covers at powers grow at least as 9ⁿ. A uniform route is unnecessary.

**General form.** Split the input by taking any P(x,y) with P(z,z) = F z openly, and P needing x. The test works if the same bound, with any finite constant, holds just for the shallowest **x** in all reducts of P, ignoring y altogether. Ordinary F z is the special case ignoring y. With a single live x of uniformly bounded depth there even exists a computable subsequence of pairwise inequivalent solutions (§5). This last construction is nonuniform in the operator.

**What a finite count would entail.** At one fixed zero A, in representatives of A, there have to be arbitrarily many ways of opening groups of closed A-subterms to obtain F z at a free variable. All groups must be present at once, with no two sites of different groups ever able to meet in any further reduction. The same A works for every P as above with target P(x,A), and indeed for mixed finite lists of targets. This strengthens the [two-colour condition](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/updated-calls.md#1-two-readings-of-the-same-term). The proof gives a cost bound on the actual arguments, including after free head steps. Separately, inside one actual reduct of F z, groups with specified literal recursive calls can be made effective (§6).

These are ordinary theorems with [targeted Lean checks](../experiments/captured-arguments/sites_lean.py). They do not rule out unbounded depth or a finite fixed count in general. In particular we do not assume that two solutions having the same observations are β-equivalent. [TLCA 25](../research/problem.md) remains open.

## 1. A literal restart after a chosen delay

Take I = λi.i and a closed normal Q with Q I →* F. Such a Q is obtained by recursively translating each application M N to h M′ N′ and abstracting over the fresh h. Use fresh bound names. For k ≥ 0 write Iᵏ after a term for k separate operands I, including no operand at zero. Application associates to the left.

    Pₖ = λu₁ … uₖ s h.h Q I (h s Iᵏ s h)
    Wₖ = I Pₖ Iᵏ Pₖ I
    G(z) = I Q I z,                        K = k+3.

The initial I, the k unused binders, s and h take exactly K successive head contractions. What results is **literally G(Wₖ)**, so F Wₖ = Wₖ. Here and below = on terms allows β unless literal syntax is specified.

Every reduct of G(z) has a weak head step. Otherwise a binder or a variable head would persist in a join to F z. These steps survive every filling, since the head never gets as far as the variable. By [weak head factorization](../research/claims/C019.md) every filling is a zero. In particular Wₖ is a closed zero, as is every closed fixed point of F.

Call the K forms **before** the release pending. Each has exactly one redex and every nonidle [parallel round](../formal/FrontierResearch/Directed/Budget.lean) has to contract just that redex. After s has received Pₖ the recursive-looking expression inside the binder has head **h**, so still contains no inner redex. In particular it does not contain a redex Pₖ Pₖ. The last substitution h:=I releases the guard and the fresh Wₖ together. Every pending form has no proper closed zero subterm. Indeed each proper prefix of the spine can expose a binder by consuming the arguments present. The remaining proper parts lie inside normal syntax, and a closed normal term starts with a binder. This includes the initial step and k=0.

Pending forms of different k are distinct. Before substituting for s one still sees Pₖ as the penultimate operand. The initial I and the partly consumed binder stages also have different head lengths or operators. Just before h fires, the sole argument is I and the two displayed copies of Pₖ inside h's body are normal. The number of their leading binders determines k. This comparison does not depend on how F computes.

## 2. Paying only for restarts

Write d(V,R) for the least number of parallel rounds on the V side of a join V →* U ←* R, infinite if none. The R side is unrestricted. The [rectangle](../formal/FrontierResearch/Directed/Budget.lean#L45) gives d(V′,R) ≤ d(V,R) when V →* V′. Indeed push the chosen rounds from V through that reduction, landing at a further reduct of their old endpoint.

There is also a different budget on reducts of **one specific W = Wₖ**. Use the following recursive definition. A term T is available at price i if W →* T and either

1. T is pending after at most i steps, or
2. i ≥ K and T consists of a reduct of G(z) with each occurrence of z filled independently by an available term at price i−K.

The definition decreases i in the second clause. The price bounds the largest number of pending steps on a lineage of the surviving calls. It ignores work in released layers. One may use any valid decomposition, with no requirement that it be unique.

**One round.** If T is available at i and T ⇒ U in one parallel round then U is available at i+1. At pending syntax use the forced step. For the second clause, project the round through the fillings. Each is a reduct of a closed zero and cannot serve as a binder in an exterior contraction. The exterior therefore has a genuine parallel step on its own. Each surviving slot receives a one-round reduct of an old filling, possibly copied many times. At a parallel root contraction the argument and body are advanced first. Substitution copies whole closed fillings and does not require another round from a copied one. Apply induction to those fillings. This also proves that every reduct is available at some finite price, by starting at zero. See `Sites.charge` and `Machine.advance` in the [stdin experiment](../experiments/captured-arguments/sites_lean.py).

**Free steps.** From clause 2 a whole weak head path keeps the same price. Each open exterior still has a weak head step. Determinism therefore gives exactly that step after filling. It does not enter a filling and the argument can be repeated. More generally any finite reduction on the exterior alone is free, including underneath binders. Never use this assertion for an unreleased pending term.

### A lower bound on every new slot

Suppose R = W and no reduct of R is pending. Take the least i with an available T at price i also reachable from R. Confluence gives existence. It must use clause 2. For **each** of its fillings V,

    W →* V,          d(V,R) ≥ K.                                            (1)

Moreover d(V′,R) ≥ K after every weak head prefix V →* V′ if V has a proper closed zero subterm. Such a V cannot itself be pending. Indeed V was available at price i−K from the **original W**, as is V′ by the free-step result. Fewer than K additional parallel rounds to a reduct of R would contradict minimality. The same proof permits any free exterior steps on the first layer at T without lowering the bounds on its copied fillings. Nothing here asserts that (1) holds at arbitrary later reducts of V.

This price is one-sided. Removing one layer does not just change the initial term to a reduct. Every child restarts from exactly W, which is the reason for the last h in Pₖ. Compare the [ordinary comparison cost](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/join-cost.md#1-what-changes-when-we-apply-f) and the [earlier two-driver comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/updated-calls.md#2-one-fixed-class-for-all-tests).

## 3. Simultaneous readings, including nested sites

Fix any closed representative A of a fixed class. A colour for an expression E(x) in a closed R = A is a finite disjoint group of positions of closed subterms of class A. Opening the whole group means replacing all of these by the free x, leaving everything else alone. Require that the result equal E(x) in open β. Only use E needing x, with no weak head normal form. In particular the group is nonempty and cannot be at the root, since that would give x itself.

Two colours are separate if no pair of their positions coincides or has a **transparent** gap. For a nested pair, cut the inner subterm out of the outer one, putting a fresh v in its place. The gap is transparent if that expression reduces to v. Both roots are closed, so no parameter from an enclosing binder enters this definition. A transparent outer subterm reaches the **exact inner one** by weak head steps, without advancing it. Factor the reduction to v at its head by [C019](../research/claims/C019.md) and substitute back. The final variable has no inner work.

Here are three useful details.

* Follow each position as a boundary. Interior steps merely change its spelling by reduction. Exterior steps move, copy or erase whole boundaries. Projecting all the steps for one colour gives a true reduction of its opening, since no filling can supply a binder. A group cannot vanish completely. At a redex (λu.L) N in the exterior case, marks in L stay in the same pieces of L, since they are closed and contain no free u. Marks in N have one copy for each use of u, possibly none. A mark cannot be the operator λu.L. Positions disjoint from the redex are unchanged. With a mark enclosing the redex, including equality with its root, advance the closed filling and leave its opening idle. Conversely, any redex of an opening lifts at that position with exactly these residuals. A free letter at a hole cannot supply the lambda. These cases, also below fresh binders, apply separately on the **same concrete step** for every colour. Induction gives the claim on finite paths.
* Disjoint positions cannot acquire overlapping descendants. For a nested pair maintain the following invariant within **each copy** of the outer mark. Replacing all descendants of the original inner position in that copy by v gives a reduct of the original gap. At the start it is the gap. Exterior steps on the outer copy preserve it or copy or erase the whole assertion with it. Inside, apply the preceding one-step check with the inner descendants as boundaries. Distinct descendants of the inner mark stay disjoint. If one coincides with the outer root it is the only one in that copy and the projected term is v. If a nested pair later has a transparent gap, perform its head path to get this very coincidence. That path works on the actual fillings without entering the inner one. Thus separation persists. This is the local argument in [Updated calls §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/updated-calls.md#1-two-readings-of-the-same-term). No backwards alignment of reduction histories is used.
* Given any finite family and any presentation of each target, advance the concrete R until **every opening** is an actual reduct of its presentation. Induct on how many presentations are aligned. Initially the empty family is aligned. Given i alignments, join the current opening for colour i+1 to its presentation with the input free. Lift the steps of the opening to the concrete term with its current fillings. By the first point every step projects to a step or an idle move on each of the i earlier openings and preserves the residual sets of all colours. Thus the first i+1 openings are now aligned. This does not simultaneously cut nested sites out of one tree. Each reading cuts just its own set out of the same closed tree.

Every such R, as soon as it has one colour, satisfies the blocking condition in §2 for every k. In each reduct the colour is still nonempty because its opening needs the variable. A sole remaining mark at the root would give the variable itself as that opening. This is excluded by the **absence of a weak head normal form**, not by need alone. Thus every reduct still has a proper closed zero subterm.

### Adding one colour

Suppose Wₖ = A for unbounded k. Start with one colour for F z at the argument of F A. Allow any finite family already present in R. For each old marked subterm Y find a finite join to R. Let c be the largest number of parallel rounds used from any Y, so every surviving old mark Y′ at every future stage has d(Y′,R) ≤ c. Choose k with Wₖ = A and K > c.

Apply (1) to this R. The fillings of the outer layer of T constitute a new colour for F z because G(z) = F z openly. It is separate from all old ones. If V were equal in position to or transparently inside an old Y′, then Y′ →* V and d(V,R) ≤ c. If a Y′ were transparently **inside** V, the proper closed zero Y′ excludes a pending V. Its free head path to Y′ now gives d(Y′,R) ≥ K. Both are impossible.

This proves more than existence of arbitrarily large finite families. Starting from **any** finite family in **any** R of the class, we can extend by one on a forward reduct while preserving the old boundaries. We used neither a bound on how often a variable is copied nor injectivity of F.

### Choosing only some of the new copies

Take a split P(x,y) as in the introduction. With H_A(x)=P(x,A), this target has no weak head normal form and needs x. Indeed identifying two free names creates no redex and preserves any weak head result. Filling y by a closed zero cannot remove a needed x, by projection, or supply a new head. Also H_A(A)=A.

Join the open layer of T to P(z,z). Advance on the layer alone. On the other arm lift the reduction with the two free names distinguished. This is legitimate since variable identification changes no constructors. We now know exactly which of the new fillings stand at x and which at y. Keep only the x positions in the new group. Every other filling has class A, so the new opening equals H_A(x). The price proof, including the argument for a transparent gap, applies unchanged. Consequently one may prescribe a different split at every addition. The initial F-colour can be forgotten at the end.

## 4. Bounded shallowest depth

A position's address is the word of left or right choices down from the root, skipping every binder. Its length counts application ancestors. In a concrete closed term there is at most one **application** with any specified address. Indeed two incomparable positions differ at a binary choice. Two comparable application nodes differ by at least the edge from the outer application. Ignoring binders is safe here because every marked closed zero is rooted at an application.

Suppose some presentation of H_A(x) has an x of depth at most L in **every** reduct. Align m colours to that presentation by §3. In the resulting common closed term each opening obtains at least one such x from a marked root. The concrete term was closed, so no other source of a free x is possible. They are different positions by separation. They are all applications before the openings, so

    m ≤ 1 + 2 + ⋯ + 2ᴸ = 2^(L+1)−1.                                      (2)

This includes dead x's, as we only use the presence of a letter at one position. Do not substitute the bound 2ᴸ without a disjointness argument. Nested readings need not give prefix-free addresses. Since §3 gives arbitrary m, no such presentation exists for an A repeated at unbounded delays. In particular inside **every** reduct cone the shallowest x is unbounded.

If P(x,y) itself satisfies the depth bound, then so does P(x,A) at every fixed A. Each actual reduction projects to P and the inserted closed zeros have no free x. More generally, suppose the bound holds on all reducts of a presentation of P(x,Z) for **one closed zero Z**, not necessarily fixed. Join to P(x,Z), project the path on the latter arm to P, and call the resulting exterior P′. Every reduct of P′ lifts with the existing Z residues, preserving the addresses of x exactly. Thus P′ itself has the bound. It is a split with the same open diagonal. This also shows why no uniformity in the spelling of A is required. It follows that each fixed class occurs at only finitely many delays in any of these bounded cases.

Another test uses a fixed finite set of infinite routes, even if path lengths are unbounded. Suppose each group can be taken disjoint from the others. By the same alignment any successful route for an opening must hit its mark. It cannot succeed for two openings, since disjoint marked positions are incomparable. The number of groups is bounded by the size of a cover of the **one** application. Even a distribution giving all reducts success probability ≥ ε > 0 gives a bound 1/ε. For this version one needs genuine disjointness, as the rightmost example of [Background calls §7](background-calls.md#noncoincident-but-not-disjoint) shows.

## 5. One indivisible input and a computable sequence

A free occurrence is live if renaming it alone to a fresh name leaves that name needed. Suppose a split P as above has only one live x in every reduct. It may have many live y's and any number of dead x's. Under a closed zero filling of y this live count persists. Name the x occurrence in question. An erasure with the fillings projects to an erasure without them, and an open erasure lifts with the fillings. The same proof applies to any later choice of a site in the projection with possibly different residual spellings of the y fillings. Recall the [erasure argument](background-calls.md#2-three-facts-about-live-occurrences). Dead positions can be erased jointly after giving them separate names. Distinct live occurrences leave distinct live descendants. Thus every presentation of H_A and every reduct of it has one live x. There could not be two because they would both survive to a join, or zero because x is needed.

Consequently a colour in §3 for this split may be reduced to **one actual mark**. Change all but the unique live x back to their closed fillings. The open equality still holds by the joint erasure. This works again after each reduction. Separation from other colours is inherited and price never needs to be inferred from mere liveness.

Suppose further that the depth of the live x is uniformly ≤ L in reducts of P. This includes the case where the number of live input positions of F z ever attained in a reduct has a finite maximum and **all live positions** have bounded depth. In that case take a reduct attaining the maximum and rename just one of its live positions x, all others y. The chosen live occurrence must always have just one live descendant since each other live occurrence also keeps one. The general split test does not require bounding the multiplicity at y.

**No nesting between separate single marks for this H_A.** If two are nested with gap D(v), then

    D(A) = A,                  H_A(D(v)) = H_A(v)

openly. Thus H_A(Dⁿ(v)) = H_A(v) for all n. The gap needs v, has no abstraction reduct since D(A) is a zero, and either reduces to v or every occurrence of v in every reduct has an application ancestor. In the second case, by the [inert layer decomposition](background-calls.md#2-three-facts-about-live-occurrences) every v in every reduct of the left side has depth at least n. For n>L this contradicts a join to P(v,A). Therefore the gap reduces to v. This also explains the limits of the conclusion when a nontrivial right stabilizer is allowed.

**A cutoff from a finite witness.** For each class A occurring in the family let m(A) be the largest number of disjoint single marks for H_A in one representative R. It is positive since P(A,A) has class A and the reduction to one mark applies. It is bounded by 2ᴸ, using the prefix-free version of (2) after advancing and keeping the live marks. From a witness achieving this maximum take c as in §3. Then

    Wₖ ≠ A whenever k+3 > c.                                                 (3)

Indeed the addition argument needs just that one equality Wₖ = A. The new single mark cannot meet any of the old ones by the gap argument. This contradicts maximality. A uniform bound on m(A) alone is not a uniform bound on c.

**Effective selection.** The condition m([Wₖ]) ≥ m is semidecidable, by enumerating finite closed representatives, disjoint positions and finite β-proofs of all required equations, including every single opening with its variable free. The split P is fixed. From any witness also find a c by enumerating joins. Let m be the largest maximum attained at infinitely many indices, and choose k₀ past the last larger exception. Search at and above k₀, dovetailing over k, for a witness with m marks. This terminates and it is maximal. Output that Wₖ and search again beyond both k and its c. Equation (3) proves pairwise inequivalence. The two integers m,k₀ need only exist. This is a computable sequence for each such F, not a claimed uniform algorithm to infer those constants from F.

The same proof works if one instead knows that for this single-live split, each H_A admits no nontransparent gap satisfying the two equations, and disjoint single-mark counts have a common finite bound over the family. In particular a common finite route cover for P in x suffices for the bound, with the gap condition still required. A depth bound under only the weaker hypotheses of §4 gives infinite range, without this effective selection claim.

## 6. Literal calls from another history

There is a separate consequence not needing a bound or any one-live hypothesis. Suppose Wᵢ = Wⱼ = A with i ≠ j. Take a closed fixed B and any congruence Θ on closed terms containing β with A and B distinct modulo Θ. One can take Θ to be just β. For a reduct of **F z itself**, with z still free, there is a group of disjoint occurrences of the **literal Wⱼ** such that

* putting z=A gives class A as usual,
* changing those occurrences to B and putting z=A gives a value different from A modulo Θ.

There is no claim that the latter value is B or even periodic.

**Forward restarts.** In any concrete term S, possibly open in z, point at disjoint *literal* pending j stages. For fixed X let S[X] replace those sites by X. For each actual one-step reduction S → T there is a set of disjoint literal pending j stages in T with T[X] = S[X] openly for every fixed X, using the same set for every X. This is stronger than the zero filling rule of §3, since it keeps updating the sites even when their roots contract.

* A step **at or inside** one stage is the unique forced tick of §1. Before the last tick the actual subterm is the next pending stage. Mark it, giving X on both readings. On the last tick the actual subterm is exactly G(Wⱼ). Mark the **whole fresh child Wⱼ** there. This replaces the old reading X by G(X) = X. Never mark the surrounding G as the child.
* In an exterior step the stage cannot be the lambda consumed. Each remaining copy has the same closed syntax, including when it was in the body of the contracted redex. Exterior substitution therefore gives precisely the step on the reading as in §3.

Induct on any finite path, composing the updates. An effective group cannot disappear since then the changed and unchanged readings would be identical. Moreover, at the end of the path finish **only** the remaining ticks through the next release of each marked position, one position at a time. They are disjoint, the exterior stays fixed, and the resulting marks are all literal Wⱼ by the last-tick rule. This does not reduce the whole target back to Wⱼ.

Now take a join Wᵢ →* S ←* Wⱼ. The first path makes S i-available at some finite price by §2. On the second path start with the entire pending Wⱼ, not with an unspecified representative of its class. The preceding induction gives pending j positions at S with reading X for every fixed X. Taking X=B proves existence for the minimum below. Neither arm needs to reduce to the **source** of the other.

Among all i-available terms in which some such group changes the result modulo Θ choose one of least i-side price. It cannot be pending i since all pending terms are zeros with no smaller closed zero and different pending formats are distinct. Decompose it at its first release. A selected j site cannot strictly contain any child, as the child is a closed zero. In each child, changing **all** selected j sites in that child has no effect modulo Θ by minimality, including if the child itself had been selected. Thus omit all these changes. This use of congruence is inside an exterior with **closed** fillings, so abstraction of its finitely many holes justifies it even under binders. None of the remaining changes is inside a child, so making them does not affect the omission. Some effective group must remain in the exterior. Restoring all the children by A preserves both readings up to β.

Join this open exterior to F z and transport the pending j positions, keeping z free. Continue each remaining pending stage to release, without touching its successor. Each now gives a literal Wⱼ and the reading at B still works. The same history works in every subsequent reduct after exposing the fresh restarts again. This argument identifies syntax at the end by forward transmission. It does not infer who supplied an earlier event from a later match.

**Simultaneous prescriptions.** For any finite list of choices of B, Θ and indices ℓ with Wℓ = A, including repeated choices, there is a separate effective group for each in a **single** reduct. Here are details to avoid double-counting the same root.

Take the effective tests just proved, using index j for each of them initially. All their unmodified open exteriors are actual reducts of F z. By finite confluence choose a common further reduct with a forward path from each exterior. Transport that exterior's marks along **its own path** by the forward restart rule. These yield groups at positions of the very same finite tree. No agreement on ancestry of those positions is required. Across groups any overlap is equality of positions since pending j terms have no smaller closed zero. Advance each distinct position in the union to a fresh j restart once, retaining all its group memberships. At each position in the union insert an identical complete binary tree, giving a different leaf address to each requested test. At a branch use a two-name term M obtained by joining Wᵢ and Wⱼ. Its pending i and j sites are disjoint. Replacing just the i sites by a fixed X gives X, for every fixed X, and likewise on the j side. Thus M(X,A)=X=M(A,X) on fixed inputs and all-A gives A. A change at one leaf address everywhere in a single such tree, with all sibling subtrees at A, gives exactly that fixed input at the root.

Spell the leaf at the address for a chosen test by its required Wℓ. Each variable can have several occurrences. Use all copies at that address in exactly the selected trees for that test. Each addressed change therefore has the old result modulo Θ. Call the result D(z). The tree insertions give D(z) = F z **by conversion**. We need no forward insertion into an existing A. Choose J with D(z) →* J ←* F z by open confluence. Start at the actual literal Wℓ leaves in D and transport the groups on the **first** path by the restart rule. They stay disjoint because one exterior step never merges distinct disjoint residuals, and a release moves strictly within its own site. The second path proves that J is an actual reduct of F z. From J finish each surviving pending phase as before to obtain the required literal calls. This proves the simultaneous claim, and the argument still works after further reductions. It does not assert that making two changes together preserves either answer.

## 7. What remains

The depth criterion refutes finiteness in a case where the [route bound at powers](background-calls.md#6-an-exponential-test-on-finite-syntax) by itself is inconclusive. Section 6 also places the specified recursive histories in actual reducts of **one** open application. It tells us what a separate change does, up to the separation test. It gives no upper bound on the number of such histories for an arbitrary open computation.

Two gaps remain in this direction. Even one live occurrence can move to unbounded depth, as in the nested rightmost example. And an operator taking only values with abstraction reducts need not satisfy the inert projection used here. In the first case a more general obstruction would be a bound on the number of separate readings of **any one needed split** at each proposed repeated class, without bounding raw path length. The price inequality gives a way to test such a bound before paying for a whole background computation. The second case requires an argument allowing actual interaction across the boundary. No finite example or general exclusion follows yet.
