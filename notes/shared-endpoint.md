# Both arms of a fixed-point proof can be cheap

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7815916082) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7815999415) · [Transfer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7816056424) · [Padding](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7816331964) · [Review](../reviews/shared-endpoint.md)

[Proof order](proof-order.md) left open whether the price on the other arm could restore an induction on previously released links. **One parallel round on that arm suffices.** We also measure the number of extra layers needed to reduce the price further. All costs refer to actual parallel β reduction including under abstractions.

Use the nonhalting example of [Delayed register](delayed-register.md) with linear addresses as in [Proof order §1](proof-order.md#1-the-two-index-schemes). Write B[x] for the literal body of F, Aⱼ for the failed call, Vⱼ for its raw front and Uⱼ for the raw back. Retain the iterated, unnormalized address tⱼ unless indicated. The reductions are

    Aⱼ →* B[Aⱼ₊₁],    Vⱼ →* Aⱼ,    Uⱼ →* S,    S = L L I,    L = λl v.B[l l v].

Each Aⱼ is β-equal to S by the link at j+1. The numeral for j has p(j+1) operands, with p ≥ 1. Let d(X,Y) be the least number of parallel rounds from X in a join with Y, with no bound on Y. Put b(l) = (p+1)(l+1)+1. For Z either Aⱼ or Vⱼ we prove the following.

* Some Z →* Y has **one common endpoint** Y ⇒ R ⇐ᵖ⁺² B[Y]. No such reduct admits even a one-sided price d(B[Y],Y) below p+2. The original list has p = 1.
* Every Z →* Y satisfies d(Z,Y) + d(B[Y],Y) ≥ b(j+1). Thus even the optimum shared proof requires preparation price at least (p+1)(j+1).
* For the explicit guarded failure controller and integer 1 ≤ c ≤ p+1, let n be the **least** number of surrounding B layers for which some reduct W of Bⁿ[Aⱼ] admits d(B[W],W) ≤ c. Then

      (p+1)j+c ≤ cn,                 c(n+1) ≤ (p+1)(j+2)+11+c−1.

  The same bounds apply to the least n for a common join with one round from W and c from B[W]. Thus the linear coefficient is exact. The assumption on the controller is needed in our lower-bound proof.

These are calculations on spellings of one class. The nonhalting operator still has infinitely many fixed classes by the tag injection in [Delayed register §4](delayed-register.md#4-what-every-proof-must-pay). The general transfer in §4 works with arbitrary fixed-point proofs subject to explicit context laws. [TLCA 25](../research/problem.md) remains open.

## 1. Two slots suffice

For each i there is an open reduction B[x] →* H[x] taking at most

    t = (p+1)(i+1)+11

rounds and satisfying B[Aᵢ] →* H[S]. The letter t without subscript is a price here.

At the old wrapper of B[x] take i successive fronts, following the wrapper down the first child each time. At the resulting stage take one more front. The two consecutive slots there are Vᵢ and x. Decode Vᵢ just to Aᵢ. This gives H[x]. Now start with B[Aᵢ], do the same first i moves, then take a **back** instead of the final front. The slots are Aᵢ and Uᵢ. Decode Uᵢ to S. This gives exactly H[S], since the old terminal is retained after the new child on either route.

On the open side use the [nested development](proof-order.md#3-attaining-the-bound) for i+1 fronts. Prepare the self-applications down the branch, one per round, then supply each of the remaining five arguments simultaneously at every frame. Use one round to normalize the leading index in Vᵢ and at most p(i+1)+5 to finish it, clearing the three new identity guards together. Leave the final copy of tᵢ untouched. This gives i+1+5+1+p(i+1)+5 = t. The open reductions always retain the old wrapper exactly once and never need to inspect x. Thus we may do unrelated parallel work inside the hole in every round.

## 2. Arrange for the two arms to meet

First give H a one-round return inside a reduct of H[S]. Write

    S′ = (λv.B[L L v]) I,               S → S′ ⇒ B[S′].

The latter round contracts the inner L L under the binder together with the outer redex. Write the open sequence of §1 one round at a time as B = C₀ ⇒ … ⇒ Cₜ = H, allowing idle rounds. Put

    D₀ = S′,              Dₖ₊₁ = Cₖ[Dₖ]       for k < t.

Then Dₖ ⇒ Cₖ[Dₖ] for 0 ≤ k ≤ t. For the step advance Cₖ to Cₖ₊₁ simultaneously with the preceding return. Hence S →* Dₜ. Put W = H[Dₜ]. We have

    B[Aᵢ] →* H[S] →* W,                  W ⇒ H[W].

Next split the **same open reduction** into n ≥ 1 parts, each taking at most c rounds, where nc ≥ t. Write their endpoints as B = H₀,…,Hₙ = H. Put

    Y = H₁[…Hₙ₋₁[W]…],                  R = H₁[…Hₙ₋₁[H[W]]…].

At n = 1 these are just W and H[W]. From Y advance W in one round. From B[Y] advance each of the n outer contexts by its own part, in parallel, leaving W alone. Both give R. Also Bⁿ⁻¹[W] →* Y.

For the first assertion take c = p+2, n ≥ (p+1)(j+1)+11 and i = j+n. Then nc ≥ t and

    Z →* Aⱼ →* Bⁿ⁻¹[Aᵢ₋₁] →* Bⁿ⁻¹[W] →* Y.

Only the failed tests through i−1 are needed. The lower bound p+2 is [Proof order §§2–4](proof-order.md#2-a-single-path-and-two-paths) on every reduct of either spelling.

For the padding assertion use i = j+1 instead. Now Aⱼ →* W and the construction starting at Bⁿ[Aⱼ] works as soon as c(n+1) ≥ (p+1)(j+2)+11, using n+1 parts. Rounding up gives the stated upper bound.

**Cost of preparing the proof.** First d(B[Z],Z) ≥ b(j+1). Otherwise follow the unpriced old wrapper of the first field of Z against that many [cofinal waves](proof-order.md#1-the-two-index-schemes) on B[Z]. A fresh front of index l ≥ j+1 requires b(l) rounds to match the call at j+1. Earlier fronts and backs are excluded by (1) of Proof order at j+1. The old input Z is excluded there too. This argument allows the initial register guards in the raw front. The [triangle inequality](join-cost.md#1-what-changes-when-we-apply-f) now gives

    b(j+1) ≤ d(B[Z],B[Y]) + d(B[Y],Y) + d(Y,Z) ≤ d(Z,Y) + d(B[Y],Y).

In the last step use context lifting and Y a reduct of Z. The direction of the first price is essential.

## 3. Necessary padding

Use the guarded failure branch

    M = λm r t.t I (λw.B[m m r (s(w))]) t

with the same generators, registers and linear indices. This is the explicitly guarded version of the first example of [Proof order §1](proof-order.md#1-the-two-index-schemes). In this section s is the successor adding p operands. Every pending test must get through the address applied to I. We do not assume this of an arbitrary implementation of the test.

For c = p+1, n ≤ j would make Bⁿ[Aⱼ] a reduct of Aⱼ₋ₙ. The exact minimum p+2 on that cone excludes it. This gives cn ≥ (p+1)j+c. In what follows 1 ≤ c ≤ p.

**An unequal index costs at least b(j+1).** This extends (1) of Proof order to d(Aₗ,Aⱼ) for l > j. Indeed for fixed budget r < b(j+1), follow the unpriced old of Aⱼ against r waves on the priced first field. Any fresh front at h ≥ j+1 costs b(h), and earlier fronts or any backs are excluded by (1) at j+1. An old match gives d(Aₗ₊₁,Aⱼ₊₁) ≤ r. To see that this cannot repeat indefinitely, at the outset choose a common reduct reached at price at most r, retaining the priced old mark in the factorization and in its continuation. Their pending addresses differ, hence it is a binder. As in the [joint descent](proof-order.md#why-equality-of-slopes-is-still-excluded), the two old wrappers match already in that common reduct because they match along its one continuation to the waves. Their shared argument is a strictly smaller common reduct of the next calls. It reduces to the shared argument in the waves, which is reached at price ≤ r from the next priced call. Maintain this pair of endpoints at each step, factoring the priced path to the later endpoint and continuing that endpoint to the next waves. This gives infinite strict descent.

**First switch.** Write Zₘ = Bᵐ[Aⱼ]. For any raw print Xₗ, front or back, including normalized addresses, we claim

    cm + l+1 + d(Xₗ,Zₘ) ≥ (p+1)j+c+1.                         (1)

Choose a violation with least m, and let r be its price. On the charged side we can freely advance Xₗ to any reduct by projecting its r rounds over that advance.

Here is the comparison rule for a free advance to Bʰ[T] with h ≤ m. At the first outer field extend the comparison to r waves on the priced field. Follow the unpriced old wrapper. If it meets a fresh print at index a, that print has had at most r−a−1 rounds by the first-appearance bound. This violates (1) for m−1 and a. If it meets the old wrapper we have the comparison for the remaining fields at price at most r. Repeat through h fields. A switch anywhere would have smaller m and price plus new index plus one at most r. Consequently d(T,Zₘ₋ₕ) ≤ r.

* For a back, freely advance through S to Bᵐ[S]. This gives d(S,Aⱼ) ≤ r, impossible by the bound b(j+1).
* For a front with l+m ≠ j, freely advance through Aₗ to Bᵐ[Aₗ₊ₘ]. The unequal-index bound gives the same contradiction. One may use normalized addresses throughout the charged arm.
* Suppose l+m = j and m > 0. Advance only to Bᵐ⁻¹[Aⱼ₋₁] with a normalized last address. The comparison with B[Aⱼ] needs a binder on the priced side. Even the address applied to I takes pj+1 rounds before reaching I. Its substitution into the variable-headed test cannot accelerate this string of identities. Hence cm+l+1+r ≥ (p+1)j+(c−1)m+2 ≥ (p+1)j+c+1.
* At m = 0 and l = j, normalize the index of the raw front. Its pending I cannot match the address of Aⱼ and it has to pass the leading numeral applied to I. Thus r ≥ p(j+1)+1, which suffices.

This proves (1). It is important that the last test is charged only **after** free advance to the penultimate call. No addition of costs of successive tests in a parallel computation is justified here.

**Stripping the layers.** Suppose Bⁿ[Aⱼ] →* W with d(B[W],W) ≤ c and cn < (p+1)j+c+1. Starting with d(W,Zₙ) = 0, show d(W,Zₘ) ≤ (n−m)c down to m = 0. For m > 0, d(B[W],Zₘ) ≤ (n−m+1)c by the triangle. At that many waves on B[W] the unpriced old cannot meet a new print by (1) at m−1. This leaves W in the priced old slot, as required.

Thus d(W,Aⱼ) ≤ nc. Now nc+c ≤ (p+1)j+2c < b(j+1) and the bound b grows faster than c. By [Proof order (2)](proof-order.md#2-a-single-path-and-two-paths), d(W,Aⱼ₊ₖ) ≤ nc+kc for every k. Adding the fixed price d(S,W) contradicts d(S,Aⱼ₊ₖ) ≥ b(j+k+1) for large k. In fact cn ≥ (p+1)j+c+1 for c ≤ p, even allowing unlimited work on the other arm.

## 4. Transfer from any one fixed-point proof

Let X ⇒ᵃ R ⇐ᵇ B[X]. Take B₀ = B, and layers Bᵢ satisfying the following for one full development denoted by a star.

* If u ⇒ v then Bᵢ[u] ⇒ Bᵢ[v] and Bᵢ[u] ⇒ Bᵢ₊₁[v].
* (Bᵢ[u])* is literally Bᵢ₊₁[u*].

For instance take successive full developments of the open list layer. The old application a x with permanent head a protects x in every reduct, so full development acts separately on the substituted term. There is no such hypothesis on the fixed spelling X or on the terms it is compared with.

**Transfer.** Let Y =β X, c ≥ 1 and (n+1)c ≥ d(X,Y). Some reduct W of Bⁿ[Y] has one join

    W ⇒ᵃ Q ⇐ᵇ⁺ᶜ B[W].

Write Xᵢ,Rᵢ for i full developments of X,R. A parallel edge u ⇒ v implies v ⇒ u* by the [triangle](../formal/FrontierResearch/FastestPoint/Development.lean), hence u* ⇒ v* by using it twice. Consequently a path of h rounds from X ends at a term reducing to Xₕ, by induction on the path. In the first round from X to x, use the induction hypothesis to reach h−1 developments of x and lift x ⇒ X* through those h−1 developments. At h = (n+1)c we therefore have Y →* Xₕ. Developing the given join h times gives

    Xₕ ⇒ᵃ Rₕ ⇐ᵇ Bₕ[Xₕ].

Prepare W by reducing the successive outer B layers to the layers with indices c, 2c, …, nc around Xₕ. From W perform the a rounds inside. From B[W] move each exterior layer forward c developments simultaneously. This leaves the same outer n layers around Bₕ[Xₕ]. Now use b rounds inside, reaching the same endpoint. In particular X ⇒ B[X] gives a shared one-round join after enough padding of **any spelling in the class**.

This transfer does not assume that Y has any prescribed reduction direction toward X. The layer laws are substantial. If the hole in a general operator can consume arguments, a full development may cross that boundary. The [stdin check](../experiments/shared-endpoint/trace.py) proves the transfer at c = 1 for the existing λ syntax from the stated laws and also checks the two nested constructions of §2 from their parallel lifting premises.

## 5. What a printer would still have to do

Even with an unknown machine one can retain the upper witness of §2 for the original p = 1 test whenever all tests through i−1 fail. Require also that a data trial at j include a joint proof on its y with both prices < j+3. This still tries every fixed y at arbitrarily large addresses after any halt. Then **for every j ≥ 4** there is an effective method to find a reduct of the raw Vⱼ with both prices < j+3 on one join.

Use n = 2(j+1)+11 and i = j+n. If the first success k is in [j,i−1], take B to the power k−j+uk on P, following [Proof order §4](proof-order.md#4-what-a-trial-can-certify). The six steps P →* B[P] suffice on one arm, with no work on the other. For k < j use S′ on fallback or lift the supplied join under uj layers in data mode. Otherwise §2 applies. The change of proof check is made by the same effective installation with the test referring to its own actual F.

Thus charging the two arms after an arbitrary advance still allows reliance on later links. The price from the original raw spelling to the submitted spelling gives a genuine additional constraint. Can a printer which pays that price still arrange coverage of every unwanted class while keeping a chosen class separate? This issue remains even though every fixed spelling of the operator has some finite proof.
