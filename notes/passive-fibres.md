# A finite class of complete histories at the common tagged answer

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7832336015) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7832382158) · [Quadratic bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7832679530) · [Review and checks](../reviews/passive-fibres.md)

Consider the least congruence R identifying all **closed zeros**, terms with no abstraction reduct. Can two different β-fixed points agree in R, with no third complete β-history in that R-class? **Yes, even when the class includes the standard fixed points of Curry and Turing and a common answer to arbitrarily delayed tagged calls.** There are infinitely many fixed classes elsewhere. This separates a local count from the global requirement in [TLCA 25](../research/problem.md).

There is a quantitative reason the other histories cannot enter. Start at the literal common answer p. Perform H parallel rounds, then replace any number of disjoint closed zeros by other closed zeros. If the changed term represents an unlisted class, its predecessor depth is at most 3H(H+1)/2. **Quadratic growth is necessary**, even for a single change from Ω 0̄ to Ω 1̄. One stored operator can be prepared while earlier copies of that same operator are already running.

These are ordinary proofs. The [Lean experiments](../experiments/captured-arguments/fibres_lean.py) check parts of the reasoning, including the actual parallel substitution in the lower bound. They do not formalize the list implementation.

## 1. Statements

Work with finite untyped terms modulo β. Write F[x] for a template and F for λx.F[x], using fresh binders. Write F⁰[x]=x and use inlined iteration. A complete history from y is a sequence of closed classes y=y₀,y₁,… with F[yᵢ₊₁]=yᵢ. Put D(F)=⋂ₙ im Fⁿ. For an injection there is exactly one complete history from each y in D(F), and no others. In particular all periodic points belong to D(F).

For every integer m≥2 there is a closed β-injection F with precisely m **listed** classes, all fixed, one designated p. Use b(i)=Ω ī where ī is a normal Church numeral and Ω=(λv.v v)(λv.v v). If T is any congruence between the one generated over β by b(0)=b(1) and R, inclusive, then

    D(F) ∩ [p]ₜ  =  the listed classes.                                (1)

Here the members on both sides are β-classes. The result is uniform over the entire interval of congruences. For m=2, a reduct of each of the two answers differs from the other at **one** b(i) site. The usual fixed-point programs in §2 all yield p itself, not just members of its T-class. Outside [p]ᵣ there is a closed injection of all β-classes into fixed points, and similarly into disjoint cycles of every least period.

For any listed starting template L, either p or a displayed name, suppose

    L →ᴴ U,          y →* V,                                            (2)

where the first arrow counts parallel rounds. In one round contract any subset of initial redexes, inside first, allowing idle rounds. Suppose U,V are the same up to changing disjoint closed zeros, possibly under binders. For every n≥0 we have

    y unlisted and y ∈ im Fⁿ    imply    2n ≤ 3H(H+1).                    (3)

No bound is required on the right path. Formula (2) is the description of equality in R for some H, by [Repeated inputs §7](repeated-arguments.md#7-an-exact-count-inside-a-quotient-class). In particular the bound applies to a *single* fixed witness of agreement in R at every proposed depth n. This proves the upper inclusion in (1) once (3) is established.

The lower bound gives constants a,c>0 and, for every j≥0, a path in at most a+cj parallel rounds from p whose result with exactly one indicated b(0) changed to b(1) has depth at least j(j+1)/2 and **finite**. Depth here is the maximum n with a preimage under Fⁿ.

## 2. Changing the releases

Use the [list conventions](repeated-arguments.md#3-installing-countably-many-colours) of Repeated inputs, with m−1 names Xᵢ. Numerals in packet tags and keys are distinct normal codes. In this note J is the [normal list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/finite-without-return.md#2-normal-generators), and pairs are Church pairs, nested to the right. The spelling of F[x] is literal, including at open x.

    F[x] = J(⟨0,x⟩),       Xᵢ = J(⟨1,i⟩),       p = J(⟨2,I⟩).

Retain the actions ⟨1,i⟩ to ⟨0,Xᵢ⟩ and the anchor ⟨2,I⟩ to ⟨0,p⟩. Use distinct indices with no additional identifications. For each i reserve a key with b(0) assigned to p and b(1) to Xᵢ, using the tag-3 leaf links of [§4 there](repeated-arguments.md#4-filling-the-tables). This gives the lower inclusion in (1) and the stated simultaneous edit. One may simultaneously include all finite and partial computable tables on the listed answers with separate keys. Reserve the extra instructions below regardless. Use tag 4 for filler.

Remove the general rate schedule. The new releases are links from ⟨2,I⟩ to ⟨0,S⟩ at the following literal S.

* For each d≥1 take the rotating seed on d further copies of itself,

      Δ_d = λx₁…x_d.F[x₁ x₂ … x_d x₁],     S_d = Δ_d Δ_d … Δ_d.

  There are d+1 occurrences. Each S_d reaches F[S_d] by d weak-head contractions. The first gives Curry's fixed point up to β. Compare the [open rotating seeds](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/rotating-seeds.md#1-precise-statement).
* Use Θ F, with Θ=A A and A=λu f.f(u u f), Turing's choice. Also take D D t with D=λd v.F[d d v] at every closed label t.
* Take all k≥0 and closed t in the following [tagged family](zero-origins.md). Write H_e[x] for F[x] with a variable e placed before the initial stage and terminal heads, so that H_I[x] reduces to F[x] in one round on a free x. Explicitly the initial f₀ f₀ g₀ and g₀ f₀ g₀ become e f₀ f₀ g₀ and e g₀ f₀ g₀. Leave the normal generators, indices, pair and input intact. With k separate copies Iᵏ put

      Q = λe x.H_e[x],
      Pₖ = λu₁…uₖ s v h.h Q I (h s Iᵏ s v h),
      Rₖ(t) = I Pₖ Iᵏ Pₖ t I.

  Application associates to the left, so no f₀ f₀ or g₀ f₀ redex remains at a guarded head. Q and Pₖ are normal. Releasing the call gives I Q I (Rₖ(t)) after k+4 steps. Its first binder is H_I[Rₖ(t)]. The same **one fixed Q** is used throughout.

For an arbitrary printed t it suffices to use a prescribed evaluator spelling of t, left untouched after its computation on the syntax code has been installed. It reduces to t. This covers all labels up to β, which suffices for the assignments. The spelling actually printed is used for reductions, including t with active subcomputations.

Finally put U=S₁ and reserve a fresh key l. Add the links in the indicated order of their two ends

    ⟨0,p⟩  to  ⟨0,U⟩,            ⟨0,U⟩  to  ⟨3,l,b(0)⟩.

There is **no** partner at b(1) on this key. Include a release ⟨2,I⟩ to ⟨0,U⟩ as above. At all addresses k that release S_d require k≥d. Reserve positive addresses for these links. Give releases and actions disjoint computable address sets. Use large action addresses as in §3. All assignments use a computable stream with filler, using literal self-reference as in the previous construction.

Each S is fixed by its own calculation, before any link is used. Since F[S]=p by its link, it equals p in β. The extra two links do not merge different tag-0 fields. Thus the [kernel proof](repeated-arguments.md#the-rate-releases) gives injectivity. It also gives

    J(⟨3,l,b(1)⟩) ∉ im F,                                             (4)

since that leaf has no edge even after taking β-classes of all packets. This uses the rigidity of b(i), whose only reductions are identity steps.

## 3. Uniform prices and separation

### Computing the packets

The dispatcher exposes a packet binder only after dropping the last raw tag. We need one constant b≥1 bounding the remaining parallel rounds to each specified tag-0 spelling. We do not bound the work before that binder. Use the [literal Scott accumulator](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/fixed-endpoint.md#literal-dispatch-and-sparse-addresses) with several successive loops. In a loop with zero continuation and successor continuation use a term of the form

    Θ (λr n y c.n (c y) (λj.r j (step y) c)).

This is unguarded notation. The syntax is made normal where required by the standard identity parameter of that dispatcher. An accumulator step formed with variable heads and abstractions is already normal and is left intact. A computation on a Scott numeral consumes its counter by weak-head steps. No step in the accumulated value is required as long as it is passed to the next iteration or to a continuation putting it in a passive field. One can check the head calculation on variable branches first and then substitute the continuations. Each loop receives all its arguments and the final raw tag remains on the stack through every loop. No intermediate counter or continuation can therefore be the first binder of the whole call. Put the last ignored tag binder immediately before the packet binder. There are no remaining loops or counter tests then. The finite assembly redexes in the stored data are accounted for below. Numeric indices and arbitrary label codes are built literally as in [Repeated inputs §3](repeated-arguments.md#the-rate-releases).

Use fixed open paths from a decoded copy of the operator to F and F[z] as needed. In particular the bodies inside the following accumulations may use one formal operator parameter until it is filled by a fixed evaluator spelling. Parallel substitution carries each open path through all copies at one fixed total price. For the finitely many fixed schemas this already suffices. For the unbounded sizes proceed as follows.

**Rotating copies.** Generate

    c₀ = λu w.F[u w],       cⱼ₊₁ = λu w z.cⱼ (u z) w.

The successor uses a variable for cⱼ. Form λx.c_d₋₁ x x, then append d copies as operands by a second loop with update a ↦ a v, using the supplied v for that expression. Even if loops share a computed argument, the literal result is copied by substitution. To reduce the prepared expression to Δ_d, contract the first application of every two-argument call simultaneously, inside first. Then do the same for the second applications. After the first round each successive call has just its w contraction remaining. Substitution of u z into the inner body is already done. The second round composes all the w arguments. Induction gives exactly λx z₁…z_d₋₁.F[x z₁ … z_d₋₁ x]. Do this separately in each of the d+1 copies, never contracting the surrounding self-application. One can keep F formal until after the two rounds.

**Arbitrary delay.** Generate a₀=I and aⱼ₊₁=λz.aⱼ z I by the first loop. One parallel round gives λz.z Iᵏ from aₖ, by induction using the fresh z. Form

    λs v h.h Q I (aₖ (h s) s v h)

and use k applications of the constructor y ↦ λu.y to add the unused binders. The same accumulator gives the initial spine aₖ (I Pₖ) Pₖ t I with the prepared Pₖ in both places. After flattening aₖ and applying it, this is the required syntax. The I Pₖ can be guarded as g I Pₖ at a variable g set to I, removing only the first identity. The fixed Q may also be installed by a fixed decoder path. No k-dependent stack or abstraction construction is required after the binder.

These instructions can be compiled before the tests at the addresses. One fixed bound b covers the open paths and the constant numbers of assembly rounds. In particular it is independent of d,k and of the label. Neither a maximum over unbounded normal programs nor free evaluation of an arbitrary right-hand term is being used.

### The names survive

Use action addresses k with k+2−b>4. As in [the directed comparison](repeated-arguments.md#separation-with-infinitely-many-names), a comparison of Xᵢ to a different Xⱼ, p or F[w] at left price a supplies a comparison to another colour's field or to the old w at price at most a−(k+2)+b. Give both extra links default colour. Their new key is private.

Minimize the left price over comparisons from Xᵢ to a different name, p or **any release spelling**. Against a name or p, the crossing lowers the price immediately. Against a release first change the opponent to F[S]. For Θ F or D D t this takes at most three left rounds by the triangle (count the final application of F). For a rotating seed or Rₖ(t), use the fact that Xᵢ is a binder. In any join with a binder the unpriced path from the release goes by its first weak-head binder up to an inner reduction to the **same endpoint**, by [exact factorization](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/formal/FrontierResearch/WeakHead.lean#L284). At the rotating seed this is already F[S]. At Rₖ(t) it is H_I[S], costing at most one left round to change the opponent to F[S] by the parallel rectangle. Now use the crossing. Even the old match returns S at lower price. This proves separation without a uniform time to first binder.

### Unlisted cycles

Use [Moving phase §§4–5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/moving-phase.md#4-two-delays-on-the-same-orbit), with period r in place of its m. We explain why its separation works here with no upper bound on the delay to a release binder. Let h/r=ρ>b+4, use argument delay one, and set

    A₀ = (λu.Ω t (u u)) (λu.Ω t (u u)),    Aᵢ₊₁ = Ω t Aᵢ,
    N = λu₁…u_{h−1} w q t a.(q I) (w Iʰ⁻¹ w q t (Ω t a)),
    Zᵢ = N Iʰ⁻¹ N (λe z.H_eʳ[z]) t Aᵢ,     Zᵢ,ⱼ = Fʲ[Zᵢ]   (0≤j<r).

Here H_eʳ denotes nested templates. Use the same variants there, allowing independent reducts of the last two arguments at Zᵢ. The Aᵢ are zeros. Each Zᵢ reaches a guarded r-layer with inner Zᵢ₊₁, and Zᵢ reaches Zᵢ₊₁ by just advancing the last argument.

Minimize d(Zᵢ,ⱼ,Y)+jρ over all labels, variants, i,j and Y a name, p or a release, assuming any finite comparison. If necessary first spend up to three rounds to change Θ F or D D t to F[S]. At j=0 the left must spend at least h rounds even if the opponent is still S_d or Rₖ(t). Until the substitution for w is made, only the sequential head steps can advance the spine, the self-step at Ω changes nothing and the last operand remains a zero. For a rotating seed each stop before its binder has a final operand Δ_d. For Rₖ(t) the last operand is first I and then Rₖ(t) itself, both admitting a binder. By exact weak-head factorization **every application reduct** on the right has a final operand admitting a binder. The restricted suffix acts inside the operator and operand, and confluence preserves the possibility of reaching a binder. This excludes a common endpoint before h rounds.

After h left rounds take the call with the substitution for w completed and the last two arguments advanced as necessary. If some of the h rounds were idle on the spine, take the cut at the actual completion of this substitution. Advance this left starting term to Fʳ[Zᵢ₊₁] with an allowed variant, keeping the remaining left budget by the parallel rectangle. The new last argument Ω t′ a′ is indeed a reduct of Aᵢ₊₁. For j>0 use the literal left layer already present. Either way the endpoint is now a binder. Bring a remaining release on the right to F[S] as above at cost at most one.

Follow the **left old** tag-0 field through the comparison, using [the literal-left estimate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/moving-phase.md#2-which-collisions-are-possible). A right print gives one of the prescribed fields at extra cost at most b+1. The right old field, when available, gives S at no extra cost. The new comparison decreases j by one modulo r, increasing i at the wrap. At the wrap the compulsory h pays for the new (r−1)ρ with ρ to spare. Otherwise jρ drops by ρ. The right preparation costs at most three in total, since the two preparations are alternatives. This contradicts minimality.

Consequently all these cycles are unlisted. The proof of [exact periods and separation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/moving-phase.md#5-exact-periods-and-two-exact-rates) now applies without a price condition on the releases. Indeed a finished forest still has only one unlisted tag-0 packet at an unlisted old input. Two old wrappers must already coincide at a common endpoint, since disjoint surviving wrappers remain disjoint on continuation to such a forest. Projection to their fields costs no extra round. At the pending head stops for Z the two kinds of last operand remain separated by the same zero test. This gives Z₀,ⱼ(t)=Z₀,ₖ(u) exactly when j=k and t=u, for 0≤j,k<r. In particular r=1 gives a closed injection into Fix(F). No claim of covering all fixed-point combinators by the releases is needed.

## 4. Changing closed zeros at a bounded price

### A chosen forward continuation

Here is a cofinal expansion for (2). It suffices to work in **one** prescribed tree obtained in H waves starting at L. Each wave extends the full parallel development of its input. Thus U reduces to this tree by the parallel triangle, as in [the forest argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/finite-without-return.md#cofinal-finite-forests). Replay this path from V. Inside a changed position skip the steps. Outside, a closed zero cannot supply a binder, and substitution acts around it without changing its free variables. Duplicated positions may be marked separately and erased positions dropped. At the end we again have disjoint closed-zero edits. This step transports no ages backwards. The ages below are read only in the chosen tree.

Use the [pending and decoded convention](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/cycle-certificates.md#2-a-finite-tree-at-a-given-price) within every list. In one wave do a complete block at each old stage and terminal, normalize the indices, move each old wrapper once and leave each new print raw. Advance each old pending print through one of the k+3 compulsory steps, completing the dispatcher at the last such step to the exact specified packet. Use the open preparations of §3, leaving each newly decoded field untouched at age zero. In every earlier decoded tag-0 packet advance its child by a wave. In other data use full development. In a layer F[z] do all this leaving the one free z untouched, advancing any filling separately. Write F_h[z] for its age h version. This has a **single occurrence** of z inside its original pair, still protected by the local wrapper a. No application in the exterior has this filling as operator. A child from address k in a layer of age h has age at most h−2k−4 if present.

For each release perform the following extra wave operations at its own recursive call. Subscripts on F record local ages. After h waves the results are as follows.

* At S_d there are h successive F_h layers and then d+1 copies of Δ_d with F_h in the body. In one wave develop the old layers and all d+1 bodies to the next age, firing the first head step of the self-application with the developed bodies. Finish the remaining d−1 head steps. This inserts one more layer of the new age and gives the new tuple. The body argument x₁ … x_d x₁ is neutral before substitution.
* At Θ F there are h such layers and a remaining Θ (λz.F_h[z]). Develop the stored abstraction and contract A A, then finish the application to the abstraction and the application of that abstraction. The new active layer and the stored copy have the same advanced age. At D D t there are h such layers and a call D_h D_h t′, with D_h using F_h and t′ the h-fold full development of t. Develop both bodies and the label and contract D_h D_h, then supply the advanced label.
* At Rₖ(t) the layers are F_{h−1},F_{h−2},…,F₀ followed by Rₖ(t′) with the same convention for t′. The first head redex and the old redexes of t′ are the only ones before the wave, by normality of Pₖ. Finish the restart and remove the guards to expose one new literal F layer, without advancing that layer.

All these descriptions follow by induction. Each outer layer can be advanced at the same time as its argument since a full development on a protected argument acts just inside it. After that development the extra steps can be done from the inside out. A wave is finite even when some labels have no normal form.

At these chosen stops, closed-zero edits leave the list structure, keys, tags and all pending prints intact. More precisely, outside decoded data every non-normal exterior stage, tail or stage prefix contains the local free a when viewed as a subterm. The whole list is a binder. The closed pieces of the normal generators and indices normalize. Every subterm of a stored pending print admits a head normal form by the prefix check in [Cycle certificates §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/cycle-certificates.md#2-a-finite-tree-at-a-given-price). The ignored-tag binder matters in that check. A pair is an abstraction with bound head, and tag and key codes are normal. Inside a rotating body the old argument consists of variables. The stored operator itself is an abstraction, and each closed partial or full application on the rotating spine reaches a binder. The same holds at A A, Θ applied to its stored operator, and the partial and complete D_h calls. At Rₖ the closed prefixes through the final call all admit a binder. In particular applying Pₖ to the unused arguments, then to Pₖ and to t′, still leaves at least the h binder of its definition. Thus a change can be in separate F layers, inside their decoded fields, or inside a free choice of label t′. In particular no closed zero can cover a layer of the active spine or an entire residual call. A term such as Ω (Fⁿ[v]) can hide many layers in a label. Those layers are passive. The whole zero cannot supply a binder on any later exterior path, and no restriction on the new label is required.

### What an unlisted predecessor can meet

Fix the original H. Let W_h consist of the β-classes of all results of these edits on age h trees started at p, Xᵢ, or any of our releases with rotating arities restricted to d≤H. This restriction applies to the root when rotating. Every decoded rotating child reached from h≤H automatically satisfies it by its address. Allow arbitrary closed labels, also their changed spellings. Only the tag-0 arguments specified above start child trees. In particular the tag-3 orphan packet is never a tree root. W₀ contains only listed values. At age zero there is no decoded print and only the labels can have edits. They are covered by the same release equations.

Write G[z] for an individual age j list layer Fⱼ[z] with any such edits away from the old argument. It has the form of a finished forest with one old packet a ⟨0,z⟩ and possibly altered data at the existing prints. Suppose

    G[x] = F[w]   is unlisted.                                           (5)

Then w is unlisted, since the listed classes are fixed. Finish a comparison of these two forests by the [local expansion argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/finite-without-return.md#reading-a-finished-forest). To recall why the comparison can be read from both sources, take any common reduct and extend it to a finished forest from one arm. The path to this same finished shape on the other arm decomposes into complete stage and terminal blocks with independent packet reductions. The weak-head stops force the complete blocks, with indices convertible to the designated numerals. This applies also to a source with changed payloads, since they remain closed under their wrappers and do not take part in the blocks. In particular it neither decides nor inspects an arbitrary closed field.

At that shape locate the right old wrapper, occurring exactly once. It cannot meet a fresh print, including a pending print from the starting layer. The only tag-0 fields printed by the program are listed, and a pending print is unchanged. The other tags cannot become 0. Thus we have the following alternatives.

1. The right old wrapper meets a decoded tag-0 field from the starting layer. Then w equals the edited child there, so w∈Wᵢ for some i<j.
2. The two old wrappers meet. Then x=w, **and G[z]=F[z] on a free z**. To see the latter statement replay just the exterior blocks and the steps at all other packets on each side. Carry the old pair with a fresh argument in it, skipping reductions internal to that argument. The old pair is literally a Church pair with a rigid bound head and normal tag. It remains so throughout every block. At the common shape the addresses are the same, and all other subterms are unchanged by this replay. This gives the open join. Projection of the original pair there gives x=w.

It is important to see the same old position in this argument. Agreement at a closed input by itself would not justify the open equality. In a changed p or Xᵢ list the old packet has a different tag. Only alternative 1 is possible there. At any age j≤h replace the upper bound i<j in alternative 1 by i<h if convenient.

### How many layers can be used before a return to a younger child?

For any y∈W_h, h≤H, take n with y∈im Fⁿ and suppose y unlisted. Put

    M(0)=0,      M(h)=M(h−1)+h+H+1      (h>0).

We prove n≤M(h) by induction. At h=0 there is no unlisted value. If n=0 there is nothing to prove. When h>0 and n>0, each use of (5) consumes one predecessor. All successive predecessors are unlisted. If alternative 1 occurs at step s, the remaining n−s is at most M(h−1) by induction. This proves the bound when s≤h+H+1, including the case of an initial p or Xᵢ list.

For the releases, suppose n>h+H+1+M(h−1). We must use alternative 2 at every test in the following finite lists, since the other alternative already gives a contradiction. Each successful test strips the actual layer and proves it equal openly to F. First test the h exposed layers. The residual calls may contain different edits in different stored copies.

* At Rₖ(t′) the rest is listed with its current label. No further test is required.
* At Θ (λz.G[z]) expand one call to G[Θ (λz.G[z])] and test the stored layer. Open equality yields λz.G[z]=F, so the residual call was listed.
* At (λd v.G₀[d d v]) (λd v.G₁[d d v]) t′ test G₀ and then G₁ in that order. The second call uses two copies of the second stored abstraction. Both abstractions must equal D by open equality under the binders. Again the residual call was listed.
* At a rotating call, index its d+1 stored abstractions by 0,…,d in order. On applying the one at the front the new tuple of indices is

      (b₀,b₁,…,b_d)  ↦  (b₁,…,b_d,b₁).

  The layer just exposed is the one at b₀. Thus the next d+1 tests cover **every original abstraction**, regardless of how often a later copy repeats. Open equality can be specialized to the neutral argument under all d binders. Every stored abstraction consequently equals Δ_d, and the residual call is listed.

In each case at most H+1 tests follow the h initial layers. All tested layers have age at most h. The original edited result would be listed by congruence and fixedness, a contradiction. This proves the induction. In particular 2M(H)=3H(H+1), proving (3). Combined with (2) and the links it gives (1).

## 5. A single edit reaches quadratic depth

Take the link with ends ⟨0,p⟩ and ⟨0,U⟩. It gives two actual open paths to the same two-field template B,

    F[z] →* B(z,U),            F[v] →* B(p,v).                         (6)

Indeed at earlier addresses expand the front on both sides, passing the old wrapper to the next level. At the selected address use the back block with old z and the front block with old v. Decode the printed ends. The resulting two slots are single occurrences, in the front and next-level packets respectively. Use no reductions inside the variable fields. Choose a positive upper price c for the first path.

The orphan link from ⟨0,U⟩ to ⟨3,l,b(0)⟩ works in the same way. Start at U, unfold once to F[U], follow the common expansion with the orphan packet, and keep the printed b(0) literal. This gives U →ᵃ⁰ M₀. Changing just that occurrence to b(1) gives the class J(⟨3,l,b(1)⟩), by replacing the **old** field on the opposite arm. Its depth is zero by (4).

Suppose U →ⁱ M and a single edit of b(0) to b(1) in M gives M′ of exact finite depth e. Let s=i+c, T(z)=B(z,M) and A=λd.T(d d). By (6) we have F[z] →ˢ T(z) openly. Then

    U →ˢ Tˢ[A A].                                                       (7)

For every one-round step P→Q of templates the self-application of λd.P(d d) goes in **that same round** to Q applied by substitution to the self-application of λd.Q(d d). Develop both abstractions before firing the original head redex. Simultaneously advance all previously exposed layers from P to Q by parallel substitution. Induction gives (7), including idle steps in the template path.

Change only the indicated occurrence in the innermost of the s exposed copies of M, leaving both stored copies in A A alone. Since A A=U=p and T agrees openly with F, the resulting term equals

    Tˢ⁻¹[B(p,M′)]  =  Fˢ[M′].

Here (6) is used on its second arm. The exact depth is e+s by injectivity. The edit is still a single occurrence, since the old slot and the other slot in (6) are both linear. Iterate from the **unedited reduct** in (7) as the next M, remembering the indicated position for the next single change. This gives prices a₀+jc and depths ∑_{l=1}^j (a₀+lc). Finally the release ⟨2,I⟩ to ⟨0,U⟩ gives p →* C(U), F[v] →* C(v), with just one indicated field. This adds a constant to the price and one to the depth. Padding the prices by idle rounds proves a quadratic lower bound for every sufficiently large budget. The coefficient 3/2 in (3) is not asserted optimal.

## 6. The remaining global distinction

A finite count inside this class cannot be turned into a finite total count simply by commuting a map into it. Suppose a closed program B distinguishes two F-fixed answers A₀,A₁. Then B has **infinite** image on D(F). This also holds for a total computable β-invariant operation on names, for any F with such a pair. Here it suffices that D(F) contain the starting values of all complete histories.

Indeed suppose B took only values V₁,…,V_s there. For each i choose a fixed answer Cᵢ among the two with B(Cᵢ)≠Vᵢ. Preselect these finitely many syntax witnesses, without trying to decide inequality. Use [waiting histories](../research/approaches/A034.md) referring to their own program u. At stage j let u j̄ search for a proof B(u 0̄)=Vᵢ up to j steps in one deterministic search. If found, give Cᵢ for the first hit. Otherwise give F(u (j+1)̄). This is ordinary syntax self-reference with a bounded test. A first hit makes the whole history equal to Cᵢ from that time onward, and therefore also at time zero, contradicting the hit. With no hit, u 0̄ starts a complete history and B misses the list, again impossible.

In particular if B commutes with F it sends complete histories to complete histories. No such B can distinguish two fixed answers while mapping all complete histories into [p]ᵣ for this example. The local count and the estimates do not rule out a different F with a finite global count above one. Nor do they assert that every fixed point reached by arbitrary productive recursion is among our specified releases.
