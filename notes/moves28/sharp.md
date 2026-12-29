# Which powers can share one binary term?

29 December 2026 · [Plan](sharp-plan.md) · [Lean fragment](SpanAt7.md) · [Limits](sharp-limits.md) · [Replay](sharp-replay.md) · [Reviews](../../reviews/moves28/sharp.md)

## Two exact answers

Use the actual [raw call and wrapper](moving-depth.md) and finite λβ. All equations with x free are open β equations. Suppose h selects a fixed point of every **closed** argument. For a closed z assume just the hit R(z) = z. Here R is the particular raw call formed with h and z. Write

    wₐ(u,v) = a(W(u,v))         Hₐ(u) = wₐ(u,u)
    Mₐ,ⱼ(x) = wₐ(Hₐʲ(R(x)),x)    j ≥ 0
    g = λb.b(h b)               Dⱼ = Mₕ,ⱼ       Eⱼ = M𝓰,ⱼ.

The raw call **still uses h** in both definitions. Its free argument is the label. With M denoting the indicated program family, ask for a single finite binary body B with

    B(x,z) = Mⱼᵏ(x)             B(z,x) = Mᵢˡ(x).

Iteration starts at x. There is no restriction on i,j,k,l beyond being natural numbers.

* For E, such a B exists **if and only if k ≥ i+2 and l ≥ j+2**.
* For D, the same equivalence holds under the additional open law h(W(z,R(x))) = R(x). It suffices to check this on the free name and substitute. The Lean hypothesis `Sure` quantifies over all one-name terms.
* Both necessary bounds hold for any closed centre V with no abstraction reduct, even when it differs from z. No hit or open law is needed in this direction.

The thresholds depend on the **opposite** program. For instance, j = 0 and i = 3 require k ≥ 5 and l ≥ 2. At one depth j the two powers can both be j+2. The exponents are those of actual closed combinators applied repeatedly to a free variable. See `powers`, `initial`, `exposed`, `mixedLower` and `Extra.lower`.

## Why one closed hit suffices for E

For closed b the selector law gives g b = h b, so g is another closed selector. Induction on j gives Eⱼ(u) = Dⱼ(u) for every closed u even without any hit. In open syntax put T x = h(W(z,x)). The first projection of the raw packet supplies Ω. The actual recursion yields

    R(x) = Ω (T R(x)) L(z,T R(x),R(x))
         = W(z,R(x)) (h(W(z,R(x))))
         = g(W(z,R(x))).

This uses the head calculation, not an open selector law for h. Thus for either choice of a in its stated scope we have

    R(x) = wₐ(z,R(x)).

The hit at z also gives wₐ(z,z) = z. In fact for h this follows already from the closed fixed point equation for the raw call and R(z) = z. It transfers to g by closed agreement. The Ω head then rules out any abstraction reduct of z. See `Seen.hit`, `rawLayer`, `Extra.sure`, `Extra.still` and `Extra.altClosed`.

## Construction of the common body

Call a one-name term u centred when u(z) = z. Say u ~ v when one binary term has u and v on the two indicated substitutions. This relation is symmetric, respects β, and u ~ z for every centred u. No transitivity is used. Below w means wₐ.

* **Direct rule.** From p ~ q and u ~ v obtain w(p,u) ~ w(q,v). Apply w to the two witness bodies.
* **Crossing rule.** From p ~ q, u ~ q and p ~ v obtain w(p,u) ~ w(q,v). Use the three witness bodies A,B,C in that order. The new body is a(wide(A,B,C)). On the first substitution its argument is wide(p,u,p) = W(p,u). On the second it is wide(q,q,v) = W(q,v). These are the two open equations proved for [wide](axes.md). No test of equality inside λ terms occurs.

Write Pᵣ(u) = Hₐʳ(R(u)). Every Pᵣ and Mₐ,ⱼ preserves being centred. For centred u,v the following steps construct the desired finite body.

1. R(u) ~ R(v) by crossing at z,z using z ~ z, R(u) ~ z and z ~ R(v), then the raw equation. Consequently Pᵣ(u) ~ R(v) for every r by induction. At the successor use the direct rule on Pᵣ(u) ~ z and Pᵣ(u) ~ R(v). A second induction gives Pᵣ(u) ~ Pₛ(v) for all r,s. When both are positive use the direct rule twice on the same pair of predecessors.
2. For every centred v, Mₐ,ⱼᵐ(x) ~ Pᵢ(v) once m ≥ i+1. For i = 0 put u = Mₐ,ⱼᵐ⁻¹(x). Cross using Pⱼ(u) ~ z, u ~ z and Pⱼ(u) ~ R(v). Rewrite w(z,R(v)) back to R(v). For i+1 descend one step of M and apply the direct rule using step 1 on the parameters and the induction hypothesis on the old argument.
3. Put u = Mₐ,ⱼᵏ⁻¹(x) and v = Mₐ,ᵢˡ⁻¹(x). Cross using Pⱼ(u) ~ Pᵢ(v), u ~ Pᵢ(v) and Pⱼ(u) ~ v. These follow from steps 1 and 2 exactly at the claimed lower thresholds.

This proves sufficiency without any finite-total assumption. The Lean terms are `direct`, `cross`, `ladder`, `middleMore` and `upper`, with the latter three repeated for E in `Extra`.

## Necessity at unequal depths

Use the [previous descent](moving-depth.md). A common binary body produces two reducts related by matching syntax, except that an occurrence of the free name on either side corresponds to a reduct of V on the other. The no-abstraction condition lets this comparison move through both β equations. A left path of length k follows the old argument through k selector layers to x. Keep the following invariant on the right, with **no** bound on that path's length. At every layer on its old path the parameter has at least i full levels in which both the old and parameter children can be followed, with the free name still present at the leaves. This is `Rightward i`. The padding lemma and persistence of the name in R give precisely this property for the right power.

Suppose k ≤ i+1. At a variable on either side, the other still has a free name in every reduct. It cannot supply a reduct of the closed V. Otherwise open the two layers. The list comparison gives a related pair for the left old child against one of three right choices.

* The old child satisfies the invariant.
* A continued selector suffix at this layer also satisfies the invariant.
* The parameter supplies i full levels. The remaining left path has length at most i. The previous equal-depth cut rules this out.

In the first two cases the left path shortened. This proves impossibility by induction on k. Swap sides to exclude l ≤ j+1. The proof uses the actual list reducts, including orientations in which the right comparison switches to a printed entry. See `block` and `Shifted.cut`.

## Nonvacuity and the remaining gap

For **any** h, take z to be the ordinary self-application fixed point of q ↦ Rₕ,ᵩ(q), with the subscript indicating the parameter inside the raw program. Then Rₕ,𝓏(z) = z. This supplies examples for E at every closed selector. Curry's fixed-point combinator even satisfies the open selector law, supplying an example for D. See `realize`, `sameExample` and `exampleSharp`.

If F(X) = W(z,h X) has finite total, the [collision theorem](twin.md) forces R(t) = z for every closed t. Then Dⱼ and Eⱼ both agree with T on every closed input, with exactly the same closed fixed classes as T. At z the exact thresholds for E hold automatically. This is `sameAction`. A separate equation is still needed for the D upper bound. Nothing here produces a finite example. The family with a larger and larger first possible pair does not exclude every pair for a single term. That quantifier remains essential for [the problem](../../research/problem.md).
