# Disjoint branching with arbitrarily many live copies

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7821407288) · [Proposed argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7821442143) · [Freezing a split](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7821537664) · [Powers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7821605602) · [Control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7821645551) · [Review and checks](../reviews/refined-arguments.md)

Suppose F z at a fresh z has no weak head normal form, and no reduct loses z. Use the [delayed fixed points Wₖ](finite-sites.md#1-a-literal-restart-after-a-chosen-delay). If Wₖ=A at unbounded k we give a necessary condition at **every sufficiently advanced occurrence of the input**. Here and throughout, equality means finite β conversion with any indicated variables free. A is a closed representative of the repeated class. A zero has no abstraction reduct. Every Wₖ is a zero by the cited calculation.

For example choose a base of ten. Start with **any** reduct of F z. There must be a further reduct T such that the following holds at **every** reduct of T.

1. Choose any live occurrence of z. A site is live if renaming just it to a fresh name makes that name needed, meaning that no reduct loses the name.
2. Put A at every other z. Call the resulting one-variable expression g. It has a single input occurrence **now**. We allow reductions that turn it into arbitrarily many live copies.
3. At all sufficiently large n it takes **more than 10ⁿ positions** to be sure of locating even one of the inputs of gⁿ z, given only the filled spelling and the exact closed filler. This is the [experiment with full syntax](zero-tests.md#1-a-simultaneous-comparison-with-costs). It applies within any chosen reduct cone of the open input. The lower bound has a linear parallel-round cost for the chosen g, with the cone adjustment in that experiment.

One can use **any fixed finite base** in place of ten, and any positive power Fᵈ in place of F. One A works throughout. The reduct T can depend on the base and on d. The choice of g is made **before n**. The size of the resulting ambiguity is about positions in one fixed spelling, not different β-classes. The input tested is the selected part of Fᵈ. We do not claim this bound for a search allowed to return a site belonging to *any other part* of Fᵈ as well.

**Infinitude criterion.** Thus it suffices, for each possible A in the W family, to find a base b>1 and a cone of Fᵈ z in which every term has *some* live occurrence with an upper bound bⁿ in arbitrarily high powers of its g. This gives infinitely many fixed classes. In §7 every needed input can always split again, no finite route list works at one application, yet this criterion applies. We give no general upper bound. [TLCA 25](../research/problem.md) is open.

The hypotheses on F follow if the fixed count is finite and above one and F has even one zero value. An abstraction at F z would persist at that input. A variable head is excluded by [C002](../research/claims/C002.md). Loss of z would give the same value at both fixed points. Finite count would then give the repeated class. There is no assumption that Fᵈ has only finitely many fixed classes.

## 1. Refinements of an input

Fix a closed zero A. Work on the countable set S of one-variable β-classes c(z) with c(A)=A and c needing z. Terms in S are zeros, since any abstraction would persist on insertion of A. Composition cj means c(j(z)). This is a monoid with identity z. In fact, in a reduction of cj one can keep each inserted j(z) as a boundary. A copy cannot supply a binder and the exterior cannot capture z. All exterior steps are possible with a letter in place of the copies. All surviving copies are reducts of j(z). There must be some since c needs its input, and each still has z. See [the projection proof including liveness](background-calls.md#2-three-facts-about-live-occurrences). The same argument works with separate closed zero fillings or their distinct residues.

Write h≤g if h,g∈S and for some two-variable P

    P(z,z)=g(z),                  P(z,A)=h(z).                              (1)

These are open equations. In a presentation of g, selecting some occurrences of z and filling the others by A is such a refinement provided the result needs z. We often use just one occurrence. There is no requirement that all the z's supplied on the diagonal remain live.

### Following a split to a new presentation

Take (1) and **any** presentation M of g. Join M to P(z,z). Lift the path on P's side to P(x,y) with the two names still distinct. Identifying free variables does not change any redex. In that common reduct M′ the x positions form a group. Restoring the other positions by A gives h. After any further reduction follow the entire group of x positions. The resulting reading still gives h. A single site still needed in that group after the other positions are restored to A gives a refinement of h.

Conversely, suppose we want the reading h advanced to a common reduct with an arbitrary other presentation of h. Starting at M′ with the other positions filled by A, join it to that presentation. Project through the A fillings. This gives an actual path in M′ with y retained, hence also on the whole diagonal. The only differences after restoring A at y are replacement of some A's by reducts of A, which do not affect the equations. In particular **all the remaining x sites** are at the exact same positions at that endpoint. This works for any later advancement. One can also track the original position in M of each surviving variable. A single opening at that endpoint refines the opening at its original site in M by the same renaming calculation. This implication needs a live final site. A dead site cannot have a live descendant, since a named erasure and any path with that name have a join still omitting the name.

This proves transitivity of ≤. Indeed for l≤h, take a witness B(x,y). Advance the reading of h to a join with B(z,z) as above. Lift the latter with names distinguished. The subgroup corresponding to its first name is now a group on the original diagonal giving l. Fill its complement by **one shared second name** to obtain a witness for l≤g. Reflexivity is immediate. We only need a preorder. Composition is monotone in both arguments. For right composition with c in (1) use P(c(x),c(y)) and c(A)=A. For left composition use c(P(x,y)).

This proof has two useful forms.

* For h≤g and any presentation M of g there is a presentation of h, each of whose live individual openings refines the opening at **some particular original occurrence** in M. All descendants keep that assignment. Use the first join and the A fillings. The same holds at any other presentation of h **after a common reduction** to which the assignments are carried.
* Finite families of groups on the same literal term can all be advanced in this way, one at a time. Previous groups are followed through the very same steps. In a raw open term this is ordinary renaming of its input sites. In a closed term with a group's positions holding different closed zeros of class A, lift the group's open steps by keeping the current fillings and project all the other groups through their own boundaries. A step in a filling is skipped on that opening. A step outside copies or erases whole fillings. In particular disjoint groups stay disjoint. This is the [simultaneous argument](finite-sites.md#3-simultaneous-readings-including-nested-sites), not inference to an earlier matching event from a later one.

We will use that a needed name always has a live occurrence. Give the finitely many sites independent names. If each could be erased, confluence would erase all those names simultaneously. As a consequence, in the first form every further presentation obtained by reduction still has at least one assigned live opening.

## 2. Choosing a smaller input consistently

Use filters H on S. Here that means nonempty upward closed subsets that are directed **downwards**, so that finitely many members have a common refinement in H. We require one additional property, called localization below.

> For every g∈H, in every presentation M of g one can select a **single** occurrence of z whose opening, with all other z's filled by A, belongs to H.

In particular the selected occurrence is live. A group giving h∈H is sufficient to locate such a single occurrence **in that very group**. Indeed apply localization to the presentation with the other sites restored to A. When the group positions originally held different closed terms of class A, restoring their actual values in place of A gives the same single opening up to β. Localization is existential, never a statement about every live occurrence.

**Existence with exclusions.** Suppose B⊆S is upward closed and for each g∈B every presentation has a single opening in B. For any f∈B there is a filter H with localization containing f and contained in B. Start with c₀=f. Schedule all finite presentations M of all elements g of S, repeating each infinitely. We need only countability, not effective scheduling with membership decisions. When cᵢ≤g use §1 to obtain a presentation of cᵢ with ancestry in M. Choose one live site in that presentation whose opening belongs to B. Set cᵢ₊₁ to that opening. It refines cᵢ and a single opening of M. Otherwise leave cᵢ unchanged. Take the upward closure of the sequence. It has the required property, since any applicable requirement remains applicable and will be visited. This works in particular with B=S. It does not assert the existence of a finite term below the whole sequence.

### Product

Multiply two such filters U,V by taking the upward closure of all products uv with u∈U,v∈V. This operation is associative by monotonicity. Its identity is the upward closure of the identity term. To see that the latter is just the singleton, if P(z,A)=z then P(z,A) reduces to z. Project the path through A. A whole z cannot come from a closed filling. Hence P(x,y) reduces to x and the diagonal gives z. The singleton has localization by the same argument with the residual of the terminal letter. Downward directedness of a product follows by refining each factor.

For localization take any presentation M of g∈UV. Choose c∈U, j∈V with cj≤g. Obtain a presentation of cj with ancestry in M by §1, and join it to the literal application of c to j by substitution. On the latter arm retain the exterior and interior expression boundaries. This gives a reduct c′ of c filled at its input occurrences by possibly different reducts of j. The common term has the assignments from M at every surviving z. Localize U at a single input of c′. Localize V at a single occurrence in that particular child. The resulting single opening of the common term is the product of those two individual openings. Every omitted child receives A on filling all its z's by A, since j(A)=A. Thus the product belongs to UV and refines a single opening in M. This proves localization on M by upward closure.

### Factorization at a specified boundary

We need a converse of a different kind. If cj∈H with c,j∈S, there exist filters U,V with localization such that

    c∈U,                       j∈V,                       H=UV.              (2)

The factors are new. We are not cancelling elements of an inclusion between products.

**One choice.** Suppose h∈H and h≤cj. Choose any particular presentations of c and of j. Join the diagonal of the witness P for h≤cj to the literal product of those presentations. Keep x,y distinct on the P arm. On the product arm decompose the common term as in the preceding paragraph, into an exterior and its individual children. Now put A at y on the P arm. We have a presentation of h, so localization of H selects **one x occurrence there**. At this same position of the diagonal we see an exterior site and a site inside its particular child. Restore A at every other occurrence of the diagonal. The resulting opening is again the product c′j′ of the separate single openings with c′≤c and j′≤j. It belongs to H and refines h. Each factor needs its input, or the product could lose it. Nothing required H to select a predetermined occurrence. The factorization of a variable site holds at *every* x on this diagonal.

**Countably many choices.** Build descending sequences cᵢ,jᵢ starting at c,j with cᵢjᵢ∈H. Schedule the following requirements, with repetitions.

* Refine each h∈H by a product in the sequence.
* On each side and for every presentation of any g∈S, if the current factor is below g, refine a single opening in that presentation on that side.

At each step choose in H a refinement of the current product and of the requested h, if any. For a requirement on one factor use as its presentation the one supplied by §1 with ancestry in the given presentation of g. Use **one choice** above on these factor presentations. The selected product satisfies the first requirement, and the corresponding factor satisfies the second whenever applicable, since its site is a descendant in the chosen presentation. These demands can also be handled one at a time.

Let U,V be the upward closures of the two sequences. They have localization by construction. Every member of H lies above a product in the sequence. Conversely every u∈U,v∈V lie above factors at some **common** index, so uv belongs to H. This proves (2). It does not use a limit term, a finite bound on how much of a factor is refined or a compactness assertion about finite syntax.

### Separation at a common representative

Suppose a finite list of **distinct** filters with localization contains the same class c. In any given presentation C of c, one can advance by reduction to a presentation with a different single position for each filter, giving an opening in that filter. To prove this, for each U in the list choose hᵤ∈U below c that belongs to no V in the list for which U is not contained in V. For every such V take one witness in U outside V. Their finite common refinement with c in U has the property by upward closure of V.

For clarity keep C **open at z**. Lift all these refinements to one open reduct C′(z) of C by §1. We have a separate Pᵤ(x,y) for each filter with

    Pᵤ(z,z) literally C′(z),            Pᵤ(z,A) = hᵤ(z).

This follows by induction on the finite list. Join C with a new diagonal, join that endpoint with the previous common open reduct, and lift the remaining steps separately with each pair of names still distinguished. See `Geometry.joint` in the [Lean check](../experiments/captured-arguments/refined_lean.py).

Localize U in Pᵤ(z,A). Its selected free z occurs at an x of Pᵤ since A is closed. In particular this is a free z leaf of the **same C′(z)** for every filter. Filling all the other sites by A gives exactly the same individual opening whether performed on Pᵤ(z,A) or on C′(z). That single opening is in U and is below hᵤ, hence still outside each excluded V. Coincidence with the position chosen for V would force both U⊆V and V⊆U. These are distinct leaves of one open tree, so their addresses are prefix-incomparable. Inserting any one closed term at all the z leaves puts a whole copy at each of these addresses. No descendant inside one copy can be inside any other. See `Geometry.copies` in the same test. This step would not follow from unequal addresses of arbitrary closed A subterms. The same conclusion is available at each subsequent reduct, by localizing again within the surviving groups. Repeated occurrences of the **same filter** can use the same position in this construction.

## 3. A reading with a filter

Fix d≥1 and a filter H with localization containing Fᵈ. All the filters below have localization. Use the algebra of [Nested arguments §2](nested-arguments.md#2-two-laws-for-an-opening) in the monoid of filters. In particular a filter U is neutral or positive when for some r≥0, respectively,

    Hʳ U=Hʳ,                              Hʳ U=H^(r+1).                    (3)

A single position in a closed term of class A supports U when its subterm has class A and the whole exterior with that site opened to z belongs to U. In particular the exterior needs z. Such a position can always be followed to at least one position on any further reduct, with the **same U**. Follow all surviving boundaries, then localize U in the resulting opening. The opening with the full group open has merely advanced by reduction. This is the replacement for the single-live hypothesis. Distinct positions initially disjoint can be followed together, since the boundaries of different groups stay disjoint. More than one copy can be live. Restoring the others can now change the class of the open term, but it stays in U by the selection just made.

For a nested pair write the exterior as c and the intervening part as j, both with a single literal input. Both fix A. The inner opening cj needs z so both c and j do too. Suppose U is supported at the outer position and V at the inner. Factor V=U′B with c∈U′ and j∈B by (2).

* If U=U′, the table in [Nested arguments](nested-arguments.md#algebra-at-nested-positions) applies to U, UB. Two neutrals give B neutral, a neutral then a positive gives B positive and two positives give B neutral. A positive then a neutral gives H^(r+1) B=Hʳ for some r. All these statements follow by taking a common large exponent and substituting the exterior equation on the left. They include equal positions with j the identity.
* If U≠U′, separate U,U′ on a forward reduct of c by §2. Lift to the whole term with the actual outer subterm used at every copy, without advancing that subterm. Keep the copy for U. Inside the copy for U′ take the same inner site, with literal gap j. Its opening now belongs to U′B=V by the product rule. We have obtained **disjoint** positions for U,V. Other disjoint positions outside the original outer subterm survive the exterior steps. Each can be chosen again by localization in its own group.

Here is the finite-family version that will be used for a maximum. Suppose a new position supporting U contains several old, mutually disjoint positions supporting Vᵢ, with gaps jᵢ. Factor each Vᵢ=UᵢBᵢ in this way. If no Uᵢ equals U, use §2 on U and all the **distinct** Uᵢ at once. Where two Uᵢ are the same, their inner positions in the same copy are already disjoint. Others lie in separate copies. The new U position can be retained disjointly from all of them. If instead just one old position contains the new one, apply the two-position argument to that pair. All other old positions are outside the old containing position. This also explains why one may not choose a different exterior reduct independently for each of several inner sites.

## 4. Disjoint positive positions at unbounded delays

**Proposition.** If Wₖ=A at unbounded k then the number of disjoint positions supporting positive filters in a single representative of A has no finite bound. This holds for every H chosen in §3. Different positions may support different filters.

Assume a finite maximum. It is positive, by taking Fᵈ with the input filled by A and localizing H at one site. There is no disjoint neutral and positive pair. Otherwise one could insert another copy of the term at its neutral position, then repeat at the new copy's own neutral position. The old positive openings outside the insertion are unchanged up to β. The copied positive has the neutral filter multiplied by a positive filter as its label, which is positive by (3). The new neutral is again neutral. A pair of disjoint neutrals is likewise impossible by inserting a term with a positive.

Nor is H^(r+1) B=Hʳ possible for any such B. To see this, use two distinct W indices at A. [Two power readings](nested-arguments.md#two-disjoint-power-readings-at-this-same-a) give two disjoint groups each opening to Fᵖ z. Choose the generation bound p to be a positive multiple of d, say dt. The argument marking pending forms up to their next restart needs no liveness bound. Thus both readings belong to Hᵗ. Localize Hᵗ at a single site of each. Put any member of Bᵗ applied to A into each site. Both replacements restore A. Opening all occurrences of the inserted input at just one site gives a context belonging to Hᵗ Bᵗ. This filter is neutral by iteration of the supposed backwards step. Localize once at each group to get two disjoint neutrals, impossible.

It follows from §3 that in comparing a neutral position with a neutral or a positive one the exterior choices must agree. A disagreement would give one of the disjoint pairs just excluded. For a new positive meeting a maximal disjoint family of positives there is **at least one** meeting with agreement. Otherwise §3 would give a larger family. Thus the needed rows of the table hold even when a filter initially attached to an outer position was not specified by the inner one.

### Prices

Use the [literal pending forms and forced ticks](finite-sites.md#1-a-literal-restart-after-a-chosen-delay) of W=Wₖ for a chosen k with W=A and write K=k+3. We spell out the adaptation of [the price proof](nested-arguments.md#4-the-price-argument-with-free-neutral-layers).

A term of class A is priced at q if it has one of the following certificates.

* It is N(wᵢ) with N a literal one-hole member of a neutral filter and wᵢ the literal pending form after i steps, i<K and i≤q.
* It is C(X) with C a literal one-hole member of a positive filter, q≥K and X priced at q−K.

Adding or stripping an exterior labelled by a neutral filter preserves price. Adding follows by multiplying the labels. For stripping suppose the neutral exterior cuts out Y of class A. Compare the Y position with the pending position or positive child in the certificate. Disjointness is excluded, and by §3 the outer choices agree. In the pending case Y cannot be a proper subterm of wᵢ, which has no proper closed zero. Its gap down to wᵢ is neutral. In the other case Y inside or equal to X would give the excluded backwards step. The gap from Y to X therefore has a positive label. The two resulting decompositions of Y are the claimed certificates.

If T is priced at q and T⇒T′ in one parallel round, **some further reduct** of T′ is priced at q+1. Project the round through its distinguished child as in [the original one-round proof](nested-arguments.md#one-round-up-to-further-reduction). Every copy is a one-round reduct of the child. The exterior with all copies opened still belongs to the wrapper's filter. Localize to one position restoring all the others to their literal updated values. This gives the same kind of wrapper with one occurrence again. Inside the selected position use induction for a priced child. For a pending child the next tick works directly until release.

At release use W→*G(W) with G(z)=F z openly. The last tick has given the latter literal term. Advance all the new W children for d−1 more complete layers. This gives Gᵈ(W), possibly after arbitrary amounts of unpaid work **after** the round. The open Gᵈ belongs to H. Localize to one occurrence in this presentation and restore all others at W. We have a one-hole member of the positive filter H with W itself as child. It is priced at K since W has price 0. Prefix the surrounding neutral freely. This is why the proof needs neither delayed fixed points designed for Fᵈ nor an assumption on periodic counts.

Pushing later rounds through the extra reductions by the parallel rectangle gives the q+j bound up to further reduction after j rounds. Take R with a maximal family and c a common bound on the number of rounds from each old subterm in joins with R. Every surviving copy still has this bound by the rectangle. Choose k with Wₖ=A and K>c. Take the least q achieved on a reduct T of R, which exists by joining R and W and using propagation. R's old family has surviving disjoint positive selections at T, each still with the comparison bound.

A pending certificate would give a neutral position disjoint from an old positive, properly containing a closed zero inside a literal pending form, or inside an old positive with the excluded backwards step. In the other certificate the new positive child X meets some old positive Y with agreement, by the finite-family argument. Their gap is neutral. Add it to, or strip it from, the certificate of X to price Y at q−K. Use at most c rounds from Y to reach a reduct of R. Propagation gives a further reduct priced at most q−K+c<q. This contradiction proves the proposition.

## 5. Returning to a finite term

There is no infinite syntax in the conclusion. For g∈S and m≥1 write Wd(g)≥m if there is a finite expression on m names with all-A value A such that opening any one name at z with the others at A gives g(z) openly. Each name may occur many times. Equivalently it is a single representative of A with m disjoint groups of A positions having that opening. Need implies all groups are nonempty.

If h≤g then Wd(h)≥Wd(g). Here are details about simultaneous refinement. For each group in turn, align its opening to the diagonal of the requested split by a join as in §1. Lift the opening's steps to the concrete term with its actual fillings. On the diagonal arm keep the two names distinct. Retain only the first-name positions in that group, restoring the rest to their actual fillings. Its opening gives h. Every other group, including the ones already refined, is still disjoint from it and has only been advanced. This proof also allows a different starting g for each group, with a **common** h below all of them.

Fix an integer b≥2. Say g passes the bound if there is a finite l≥1 with

    Wd(gˡ) > bˡ.                                                          (4)

It is a downward closed property on S by monotonicity of products and of the width under refinement. Every g passing (4) gives the ambiguity in the introduction. Indeed apply [Zero tests §1](zero-tests.md#1-a-simultaneous-comparison-with-costs) to the template in (4), with operator g, block length l and delay zero. The hypotheses hold since g fixes A and its powers need the input. With m>bˡ readings we get at least m^⌊n/l⌋ choices, eventually more than bⁿ. The cost is linear for this fixed template. This conclusion includes the version with possibly different filler residues at every sufficiently advanced reduct. For a specified literal filler use the single synchronized term of that theorem.

**Every filter H with localization containing Fᵈ has a member passing (4).** Choose M>b disjoint positive positions by §4. Use one name for each, forming an ordinary term T, and let Cᵢ be its individual openings. We have Cᵢ∈Uᵢ and Hʳ Uᵢ=H^(r+1) with r common to the finitely many positive filters. Form a tree of k levels using T, with distinct names at its leaves. Apply (Fᵈ)ʳ on the outside. Its all-A value is A. Each word opening has class

    (Fᵈ)ʳ Cᵢ₁ … Cᵢₖ   ∈   Hʳ Uᵢ₁ … Uᵢₖ   =   H^(r+k).

Indeed each successive use of (3) only raises the exponent. Take k large enough that Mᵏ>b^(r+k) and write l=r+k. Since Hˡ is directed there is a **common** refinement of the Mᵏ openings in Hˡ. By the product definition this common refinement is above a product of l members of H. Take g in H below every one of those factors. Then gˡ refines every word opening. The simultaneous argument at the start of this section supplies one ordinary finite template with Wd(gˡ)≥Mᵏ. Hence (4) for g.

We can require g to refine any specified finite list of members of H, including Fᵈ, by one more use of directedness. The work of the finite alignments need not be bounded over k. One block is now fixed and is used for every n. This step is stronger than selecting a different refinement after seeing n.

## 6. Every live occurrence after some reduction

Call a class g good if it has a presentation at which every live individual opening passes (4). This property is preserved in later reducts of that presentation. Indeed a live occurrence there comes from a live earlier occurrence and the new single opening refines the earlier one. In particular **every class g passing (4) is good**. In *any* presentation of g the opening h at a live occurrence satisfies h≤g, by a split at exactly that occurrence. Thus hˡ≤gˡ, so Wd(hˡ)≥Wd(gˡ)>bˡ at the very same l. There is no extraction of a root of a width template. Goodness itself is downward closed by the ancestry argument of §1.

Suppose every live single opening at some presentation M is good. Then M's class is good. For each of the finitely many original live sites take its single opening in turn. In it just that one position was left free and all others held A. At the current stage open together the descendants of that position, restoring the other free letters to A. The result still represents that single opening by the exterior projection. Join it to its good presentation. Project through the other A fillings and perform these steps **on the whole open term**. In this way every live descendant of the selected position now gives a single opening passing (4). To check this, assign separate names to the descendants at the join. Restoring the other A residues to plain A changes no single opening up to β. Liveness of the selected variable site is the same with and without those other fillings, by zero projection. Later work preserves this conclusion. No originally dead site acquires live descendants. Do this for the remaining original live sites to get the claim.

Consequently the complement of goodness satisfies the assumptions on B in §2. If Fᵈ were not good there would be a filter with localization containing Fᵈ and **no** good member, contrary to §5. This also proves goodness of every refinement of Fᵈ. From any given presentation reach a common reduct with the good one. This proves the opening assertion. For a nonintegral base take a larger integer. If a bounded choice as in the infinitude criterion were possible, take a common reduct in its specified cone. The chosen occurrence there would both pass (4) and violate the resulting lower bound for arbitrarily large n. Thus no A satisfying the criterion can occur at unbounded W delays.

In particular the following quantities diverge uniformly along sufficiently advanced reducts of any one power. At a live occurrence let g be its individual opening and take the supremum of Wd(gˡ)^(1/l) over positive l. The **minimum** over the live occurrences eventually exceeds every fixed base, in the sense of a cone for that base. There is no common threshold claimed for all bases. This statement uses roots of ordinary finite-template counts, without any measurement on infinite filters.

## 7. An example in which every input can split again

Take Q and R as in [Nested arguments §6](nested-arguments.md#6-a-genuinely-nested-binary-example). In this example write A₀ for the fixed point used to define F and A for an arbitrary proposed repeated W class. Use fresh binders.

    D = λd z.d d z (d d z),        J = D D,
    L(x,y) = Q(R(J x,J y)),
    G = λd.L(d d,d d),             A₀ = G G,       F = λx.L(x,A₀).

Thus A₀ contracts to L(A₀,A₀), so F A₀=A₀. The new feature is J u →² J u (J u). It has no weak head normal form even for arbitrary u, since the same head steps always remain to the left of the growing stack.

**All reductions.** A reduct of J u is a binary application tree with leaves K v. Each v is a reduct of u. The operator K is J or λw followed by a tree of at least two leaves of this same kind on w. The tree descriptions are inductive. Unfolding D D creates the two-leaf binder and firing such a binder splices its tree with v at all its inputs. Internal steps, including those in the body, preserve this grammar. Every leaf can therefore be made to give two or more leaves by further reduction. With u=z each copy is live, since each original v continues to occur in at least one child. One may rename any of the leaf operands independently and the very same argument applies.

For closed zero u each leaf has just one maximal proper closed zero, its immediate argument v. Indeed K has an abstraction reduct. D is closed normal. In any intervening λw tree the pieces using w are open in isolation and the remaining closed pieces are in earlier operators, none of which contain a closed zero. At an internal tree node both immediate children are closed zeros and the operator is a zero. Every such node and leaf is a zero by the grammar and the head calculation.

In the cone of L(z,A₀), project separately through Q and R as in [the unary and binary calculation](nested-arguments.md#6-a-genuinely-nested-binary-example). There is a chain of Q links, then a state of the open R graph with two closed or open zero arguments. Exactly one of them is a reduct of J z and contains all the free z's. There is no erasure or copying of either of the R arguments, by the exhausted graph. The Q links have just one input. Consequently each z remains live and can be made to split into arbitrarily many live descendants. The same holds for a live z in **any** presentation of F z after reaching a common reduct in this cone. Here one must use a live descendant at the join. A live site cannot have only dead descendants as these could be erased jointly. In particular there is **no** split P(x,y) of F with one live x in every reduct. Lift an alleged split to the cone along the open diagonal, then expand a surviving live x. Each power still defeats any fixed finite list of routes, by growing the initial Q chain and then using the left choice required by the R skeleton.

**A bounded choice in every reduct.** In any term of the stated cone take the z of the rightmost leaf of that J tree and restore all other occurrences by A. This is an individual opening g. In further reducts of g the chosen operand can be copied but the rightmost branch still leads to a copy. At any power gⁿ z use the same decomposition recursively, stopping at the inserted expression rather than a free letter at each previous level. The substituted expressions are zeros. Thus a surrounding J tree may acquire more leaves but keeps a next-layer copy at its rightmost leaf.

Take **any reduct of the open iterate first**, then fill its remaining z's by a common literal closed zero B. It is this filled spelling that we inspect. The question in §5 needs just the synchronized literal version of the lower bound in Zero tests §1. We do not use the separate result about subsequent reductions of that closed spelling. Now read the tree of maximal proper closed zeros from [Zero tests](zero-tests.md#3-tests-of-actual-zeros).

* At a single hole descend to it.
* At two holes with the immediate operator a zero, take the right child.
* At two holes with the immediate operator **not** a zero, branch on both. Do this at most n times. Stop other branches.

In an R state the two holes are its two operands up to order and reduction. Its actual immediate operator has an abstraction reduct. Indeed the open expression still has a head step and the immediate operator is a proper subterm. In the exhausted graph every such proper closed piece except the two input variables exposes a binder. The operator cannot be just an input variable since the open expression has a head step. These steps still work after insertion. Thus only an R node along the desired path costs a binary choice. The one-hole nodes and the J internal nodes direct us properly through the intervening structure. After n binary choices keep following the single directed path as long as possible. Include a literal match to B anywhere along it, including before taking a further step. As sizes strictly decrease there is at most one such match per path and at least one is a genuine input. Other paths may be dropped whenever the rules stop. This costs at most 2ⁿ positions, for **any** A. Taking b=2 disproves (4) by §5 for this selected g.

For the original g=F in its exposed spelling, 2ⁿ is attained. Expand A₀ to the full binary L tree of height n. At every binary branching inside Q the R term can be transposed. Do not expand any J. Thus opening any one leaf of this filled tree to z gives a reduct of the exposed iterate, with that leaf the sole input. The bound is for a search with a specified filler and whole syntax, not a bound on the number of live sites after unrestricted J expansion.

The criterion applies, so every fixed class occurs at only finitely many indices in W. F has infinitely many distinct closed fixed points. The [bounded computation](../experiments/captured-arguments/refined_check.py) tests the grammar and the position choices. The argument for all indices is ordinary.

## 8. Limit

The observation in §7 may choose which occurrence to test afresh in each reduct, but it must meet the upper bound for arbitrarily high iterations **of the chosen single opening**. To deduce infinitude for all operators with a zero value would still require such a bound, some other obstruction to the disjoint openings, or a way to turn them into more fixed classes. A literal term in which several separate openings have the same law need not obey that law after simultaneous changes. The argument has also used inert inputs essentially and gives no automatic projection through applications of terms exposing abstractions.
