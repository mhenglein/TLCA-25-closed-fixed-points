# How long a first input call can depend on its argument

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7770460032) · [Factorization](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7770709286) · [Cost](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7771121986) · [Checks](../reviews/first-demand.md)

Take any closed F in pure λβ. Use the [paths of A131](hidden-demand.md#1-results) from H[Fⁿ z]. H may be empty, may repeat its input and may have parameters. Stop at the **first** head z, keeping all pending operands, and write

    X(z) = z D₁(z) … Dₛ(z).

If F has finitely many closed fixed classes, then at sufficiently large n every such path satisfies the following test.

* If all pending operands have normal forms, even by very expensive reductions, **the entire X(Fᵏ y) has a reduct omitting y** for some further depth k. This includes hidden occurrences of y. The conclusion also holds if the operands normalize only at one periodic input in place of z.
* The required k is sublinear in the maximum number of parallel rounds to these normal forms, uniformly over H, n, paths, parameters and stack widths. For the test at a periodic point fix that point first.
* If no k works, even **one and the same operand** at the free input and at a particular fixed input must support surviving recursive calls of every normal tag. This holds in the full application as specified in §4.

This upgrades the [comparison of two different stacks](changing-arguments.md#3-exact-test). It needs no bound on the length of the computation reaching the input. A global depth still requires control of the operands across paths. Even a global depth for observations would leave hidden β-inequivalence. [Q001](../research/questions/Q001.md) is open.

## 1. A term with both inputs free

All expressions denote finite terms. Keep every parameter free, including variables opened along the path. Equality means β, without η. A tuple in operand position denotes successive application. To **lose** y means to have a reduct omitting the fresh y, equivalently a y-free representative by confluence. Losing y in X(Fᵏ y) gives one β-class at every filling of y, also at every greater depth.

Use the [bare calls and cut](replication-rate.md#1-calls-and-two-ways-to-use-the-input). With I = λx.x, take normal Q decoding F by Q I →* F. Set

    L = λd q a v w b.q I,    Pₜ = λx.x L Q t (x x),    Uₜ = Pₜ Pₜ.

Each Uₜ unfolds to F Uₜ. For normal closed t the only step in Uₜ is at the root, with one new literal successor in Pₜ L Q t Uₜ. Follow each successor, increasing generation at that step only. Exterior steps copy or erase marks. A path of b parallel rounds from generation zero uses generations at most b, since a new successor cannot fire in its birth round. In a finite reduction one can cut each surviving mark of generation g at Fᵏ⁻ᵍ y for any k at least every generation used. Reading back to the start replaces each initial mark by Fᵏ y up to β. The root case uses Pₜ L Q t w →* F w for arbitrary w.

Suppose just two different normal tags collide at V, written literally as one of the two Uₜ. Fix p ≥ 1 and M satisfying

    M(x,V) = Fᵖ x = M(V,x)                   openly.                   (1)

These exist by cutting the two disjoint groups of surviving marks in a common reduct of the calls, using a different letter on each side. Fix a bounding the parallel rounds **on both sides** to chosen common reducts in the two comparisons (1). Finiteness gives even [equality of all the calls](demanded-seeds.md#2-two-unused-arguments). The linear bound below needs only the collision.

## 2. Projecting the first call

Use weak head evaluation. One may descend into the body of a displayed binder or a chosen operand of a displayed variable other than z. Also allow descent from A N B₁ … Bⱼ to N if A has no abstraction reduct at **every** closed filling of z. Count this slot from the right, retaining j operands to its right. This covers permanent pending operands behind divergence. No decision of permanence is assumed.

**Lemma.** Let n ≥ p. After possibly swapping the inputs of M, there is one stack G(x,y) of length s with

    Gᵢ(x,V) = Dᵢ(x),              V G(V,y) = y D(y).                    (2)

Each first equality has a join within a parallel rounds on each side. In particular s > 0. More precisely, the mixed terminal is x G(x,y) for

    H[Fⁿ⁻ᵖ(M(x,y))].                                                    (3)

On the two axes keep x free with y = V, or y free with x = V. Each axis and the original term (renaming z accordingly) have a common reduct within a rounds from both, by (1) and parallel substitution. The comparisons project through a chosen path. For one round skip a selected head contraction, and at a retained one substitute the reduced operand into the reduced body. This keeps a single residual round between the states. A displayed binder or rigid head persists, with a residual round to each child. At a permanent descent the projected prefix still has the indicated applications, since the binderless operator remains binderless by confluence. If two projected prefixes end at different times on the common term, the shorter has already exposed these applications. All intervening weak head steps leave the selected operand literally unchanged. This proves the bound by iteration, with no charge per descent. See [A131 §2](hidden-demand.md#2-passing-an-argument-to-the-next-segment).

For clarity, the slots can be read backwards as well. A permanent suffix on the projected side is available on the source side too. Factor the reduction to that suffix into head steps and inner steps. Inner steps preserve the outside application, with the earlier operator binderless by confluence. Continue inside that operator, with all its outside operands still pending. Equivalently use the [permanent frame description](divergent-cost.md#1-the-machine-and-its-observations). All comparisons of the chosen operand can be made by projecting the two source prefixes to the common term. Binderlessness for every filling transports by substitution and confluence.

Now run (3) with both letters free. A display before the terminal cannot have head x or y, by keeping that letter free on its axis. A segment diverging without consulting either would diverge on both axes. For a permanent descent, the required suffix must appear before consulting either letter. Otherwise the first consultation, say x with r pending arguments, stays a rigid display on the x-axis. If r < j+1 the suffix is absent. If r ≥ j+1 the operator at the chosen application has head x with r−j−1 arguments, so supplying enough constant binders for x gives an abstraction, against permanence. If the open run diverges without a consultation, its pushes agree with those on the axes. The selected operand can thus be taken openly. At the terminal the mixed run must reach x or y by the same comparison of displays. Keep its head free on the corresponding axis. That gives exactly s operands, with the stated bounded joins. Filling this head with V and keeping the other axis free gives the second equality of (2). An empty stack would imply V = y.

## 3. Uniform erasure

Suppose each Dᵢ(x) reduces in at most c parallel rounds to a normal form. Then

    X(F^(a+c) y) loses y.                                               (4)

Indeed each Gᵢ(x,V) normalizes within a+c rounds by the bounded joins. If Dᵢ(x) →ᵃ R ←ᵃ Gᵢ(x,V) and Dᵢ(x) →ᶜ S, the parallel diamond gives R →ᶜ T ←ᵃ S, padding with idle rounds. For normal S, T is S. Mark exactly the calls inserted for the second argument V in Gᵢ(x,V). None survives in a normal form. Cut their reductions at depth a+c as in §1. Thus Gᵢ(x,F^(a+c) y) loses y. Substitute V for x and use (2). The same proof works starting from Dᵢ(V) by specializing the bounded joins **before** normalizing.

More generally it suffices in each slot to reach some S within c rounds such that **every** a-round reduct of S lacks the literal Uₜ. Normality is unnecessary. The test can mix the free and V cases across slots. A tag-free S alone need not work, since reducing S can produce the call. The [Lean check](../reviews/first-demand.md) covers the exact parallel square, leaving the projection and marking arguments informal.

**Sublinear bound under finite fixed count.** Fix any E in D₂, meaning that for each j it has a j-step predecessor in the intersection of all images of the powers of F. Every periodic point qualifies. Suppose all Dᵢ(E) normalize within c rounds. For every positive integer h there is a b, independent of n, H, the path and even s, such that

    c+b ≤ h k    implies    X(Fᵏ y) loses y.                            (5)

Use [A106, depth theorem](visible-recursion.md#1-two-tests-for-infinity) for the product operator

    T w = ⟨F (π₁ w), F (π₂ w)⟩

on Church pairs. Every fixed point is a pair by its equation. Projections identify the fixed classes with S(F)², finite. The pair ⟨E,V⟩ is in D₂ for T by pairing predecessors. Observe Gᵢ(π₁ w,π₂ w) with all parameters abstracted, applying this observer to ⟨E,V⟩. It normalizes within c+a plus constant overhead by §2 and the parallel square. Ask to see that exact finite normal tree. Its full display forces a reduction to the very same normal form, since it specifies every binder, rigid variable and argument with no holes.

By A106 the observation persists on Tᵏ ⟨V,Ω⟩ for c+b ≤ hk, absorbing the overhead in b. Here Ω = (λu.u u)(λu.u u). Projecting gives Gᵢ(V,Fᵏ Ω) with the parameters abstracted, since Fᵏ V = V. Every marked copy of Ω must disappear and no exterior redex can require an abstraction from it. Replay the normalization at a fresh y to lose y in Gᵢ(V,Fᵏ y). Now use (2). This proves (5), including when E is nonnormal. For the free case apply A106 directly at V to Gᵢ(x,–) abstracting x as well. Fill x with V only **after** losing y. Taking the larger constant permits either test separately per operand. This proves the sublinear assertion by taking k = ⌈(c+b)/h⌉ for each fixed h.

**One depth for the tree.** Under finite count take H empty and just one n ≥ p. If the costs c have a common bound over all first calls by ordinary binder and variable descents, then Fⁿ⁺ᵏ Ω has the same Böhm tree as V for one k. Indeed the computation of Fⁿ z with z open either stays independent of z up to each display or encounters its first head z. In the latter case replacing z by Fᵏ Ω and Fᵏ V gives β-equal subterms there by (5). An infinite prefix never consulting z persists at either filling. Thus every ordinary tree address agrees. By [paired inputs §3](paired-inputs.md#3-the-graph-of-calls) some power then prevents access to the free input in **every** observer, even behind divergence. No bound on the number or size of the normal forms was needed.

## 4. A single necessary operand

Consider the opposite case where X(Fᵏ y) needs y at every depth. Return to just the one collision. Put

    R(y₁,…,yₛ) = V G₁(V,y₁) … Gₛ(V,yₛ).

For one fixed i, in R with the other arguments V, the i-th argument Fᵏ y must need y in the **whole result** for every k. Otherwise mark the s groups separately in R(V,…,V), using literal Uₜ. For each i there is a path erasing that entire group. Indeed unfold its members to the failed test depth k and replay the open erasure with the residual calls for y. Now on each of these s paths track **all** groups and cut with one common depth l above all generations used. This yields s representatives of

    R(Fˡ y₁,…,Fˡ yₛ),

the i-th omitting yᵢ. By confluence they join to a representative omitting all the names. Identifying the names and using (2) contradicts the hypothesis. Cutting all groups is essential when the separate erasures used actual V in the other positions.

For this index mark the second slot of Gᵢ(V,V) in R(V,…,V). It survives every reduction by the cut of §1. The same group survives in Gᵢ(x,V) in x G(x,V), since setting x = V would preserve any erasure. In particular it survives separately inside the operand, both at x and at V. It also survives for any spelling Uᵤ of V with normal u, since the open test for this index is unchanged. At a free x one can specialize x to Fʲ w, since w := V restores V. One can even fill w with any closed term without an abstraction reduct. An erasing path would lift back to free w by skipping internal steps, just as for Ω in §3.

Consequently, for any finite collection of such tags, every representative of Dᵢ(x) has a reduct **all of whose reducts** contain a literal call of each specified tag. Join to the marked spellings simultaneously and use survival in each history. The occurrences are disjoint because the halves are normal. The same holds at V and in the applied results, with the marked positions tracked from the indicated operand. In the applied result at V a descendant need not remain in its original slot. Finiteness supplies every normal tag. By (5) for each fixed E in D₂ at least one operand fails to normalize there. To choose a single such index across all E, note that a normal form seen at any one E transfers to V by A106, abstracting the parameters. Thus the same index above works.

## 5. Why two different constants are needed

Write B(t) for λs.s t with s fresh. If E(B(t)) = A t openly then F z = B(E(z)) has the same fixed count as A. The maps B and E send fixed terms to fixed terms and are inverse there by the equations. This covers all closed terms.

**The starting depth p can be arbitrarily late.** Start with A₀ an injection with exactly one fixed class, available by [C010](../research/claims/C010.md) at a constant or by the [contractive injection](congruence-feedback.md#1-the-condition). For i > 0 put

    R = λs q.q I s,     Qᵢ I →* Aᵢ₋₁ with Qᵢ closed normal,
    Eᵢ(z) = z R Qᵢ,     Aᵢ z = B(Eᵢ(z)).

Thus Eᵢ(B(t)) = Aᵢ₋₁ t. For any m ≥ 1 take F = Aₘ. At n = m the empty observer gives

    Fᵐ z →* Bᵐ(X(z)),     X(z) = z R Qₘ R Qₘ₋₁ … R Q₁.

The first call at the bottom has only literal normal operands. Yet X(Fᵏ y) = A₀ᵏ(X(y)) never loses y, since X is onto by constant functions of 2m arguments and A₀ is injective. Hence **every** witness (1) at the unique fixed class has p > m, using the literal bare call in its comparisons. In the other direction a witness at A₀ of exponent p₀ lifts at exponent m+p₀. Apply X to both inputs and box the result m times, using Fᵐ = Bᵐ ∘ X and F ∘ Bᵐ = Bᵐ ∘ A₀ pointwise. This delay prevents outrunning the collision just by adding more normal arguments.

**Even p = 1 does not bound the further depth.** In a different family take

    A₀ = λx.I,     Aⱼ₊₁ = λz s.s (z Aⱼ),      V₀ = I,    Vⱼ₊₁ = B(Vⱼ).

Each Aⱼ has just the fixed class Vⱼ, now with E(z) = z Aⱼ for the next level. Use M₀(x,y) = I and

    Mⱼ₊₁(x,y) = B(x (λq.y (λr.Mⱼ(q,r)))).

These witness (1) at p = 1. At y = B(Vⱼ) the operand reduces up to β to λq.Aⱼ q = Aⱼ. At x = B(Vⱼ) the inside of the box gives y (λr.Mⱼ(Vⱼ,r)) = y Aⱼ. Both simplifications use the literal initial binder of Aⱼ, with no η. The unique class can equally be written with the bare call. For F = Aⱼ₊₁ at n = 1 the sole operand is the closed normal Aⱼ. Now

    X(Fᵏ y) = (Fᵏ y) Aⱼ = Aⱼᵏ(y Aⱼ).

For 0 ≤ k ≤ j the normal form is Bᵏ(y Aⱼ Aⱼ₋₁ … Aⱼ₋ₖ). At k = j+1 the innermost A₀ erases its input. So the least further depth is exactly j+1 with p,n,s all one and c zero. The comparison constant cannot be dropped.

**A negative test.** For F z = B(z T), take T reducing to I even if it also has unbounded reducts, for example (λw.I) (D D) with D = λd.d d d. At every positive n one reaches a head z T in Fⁿ z by descending through the box and clearing the outer copies of T by head steps. Yet (Fᵏ y) T = y T at every k. The pending operand normalizes in one round. Thus there cannot even be a collision of distinct normal tags. Directly B(t) is fixed for every closed t and application to I recovers t.

**Next question.** Can one force bounded cost, or find a persistent operand violating §4, at a single sufficiently deep level of a proposed finite example? The controls show why the level must be linked to (1). They leave open operators with no access after some depth, as well as unbounded costs along the ordinary tree.
