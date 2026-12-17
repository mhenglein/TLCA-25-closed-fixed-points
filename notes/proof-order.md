# How much can a fixed spelling save by reducing first?

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7815264158) · [Growth](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7815435469) · [Threshold](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7815557905) · [Review](../reviews/proof-order.md)

Consider the machine that runs forever in [Delayed register](delayed-register.md). At address j the unthreaded list prints a call Aⱼ against the fixed S. The proof that Aⱼ = S uses the next link. The reverse cost d(B[Aⱼ],Aⱼ) is at least j+3 by §4 there. Can one get a cheaper proof by first working arbitrarily far inside Aⱼ?

**Exactly three rounds suffice, and two never do.** For every j,

    min { d(B[Y],Y) | Aⱼ →* Y } = 3.

Thus a bound on the price of a submitted proof alone can miss later links even on this example. We give the exact minimum also with longer addresses. A different schedule, doubling the number of identity operands at each address, forces exponential price even after arbitrary reduction. These are results about the actual list, with no assumption on replay of proofs at a truncated program.

All arguments use pure β. There is no normalization assumption on the spellings. These operators still have countably infinitely many fixed classes. The last section explains the issue for an unrestricted printer. [TLCA 25](../research/problem.md) remains open.

## 1. The two index schemes

Retain the [literal syntax](delayed-register.md#1-no-extra-stage-argument), writing Aⱼ for A(tⱼ,z). In particular

    Aⱼ →* B[Aⱼ₊₁],             S →* B[S],
    V(tⱼ) →* Aⱼ,               U(tⱼ) →* S,
    V(t) = t I R t I,          U(t) = t I L L I.

Use test returning the failure branch at every address. A constant failure selector under the t I guard suffices, or use the existing nonhalting test in the original scheme. In the auxiliary versions below it is enough to use this selector and drop the other branches, keeping the t argument last until reaching the field. For example take M = λm r t.t I (λw.B[m m r (s(w))]) t. The streams may still be passed and the same D and Z used. B is a literal layer, a binder over a stage with one old wrapper and an empty tail. The marked path through the first binder of Aⱼ gives exactly this layer with Aⱼ₊₁ in the old slot. The raw front has the same first field up to initial guards in the register. Those guards are harmless since no test reads that argument. When following an old slot we allow any closed register and any index reducing to the indicated numeral.

Use an address reducing to λh.h I … I with g(j) operands. These are the options.

* For p ≥ 1 take g(j) = p(j+1). Put p operands in t₀ and add p at each successor, using λh.t h I … I. The original example is p = 1.
* For g(j) = 2ʲ take one operand in t₀ and s(t) = λh.t (t h).

Both successors are normal on a free t and all normal addresses are distinct and different from I. As before every Aⱼ = B[Aⱼ₊₁] = B[S] = S by the link at j+1. The tag injection in [§4](delayed-register.md#4-what-every-proof-must-pay) applies without change. Pending calls keep an address or I distinct from each tag and every comparison at a binder gives the smaller comparison on the continuation. This counts all fixed classes by the injection and countable syntax.

Write d(X,Y) for the least number of parallel rounds on X in a join with Y. The other side has no bound. An unrestricted advance on X can only decrease this price, by projecting the old path over that advance. Use also the [triangle inequality](join-cost.md#1-what-changes-when-we-apply-f). Put

    b(l) = l+1 + g(l)+1.

### A lower bound at a fresh slot

Fix i and let Dᵢ consist of S, all raw backs, and all calls and raw fronts of index l < i. Include the normalized index versions as well. For any W in Dᵢ,

    d(W,Aᵢ) ≥ b(i+1).                                          (1)

First obtain just g(i+1)+1. Use the [smaller endpoint argument](delayed-register.md#4-what-every-proof-must-pay). A join must be at a binder by the pending arguments. From the first fields, follow the old input Aᵢ₊₁. At an old input on the other side, a back or a raw front with index below i+1 this gives a comparison with a member of Dᵢ₊₁ inside a strictly smaller common term, with the same upper budget. A front at l ≥ i+1 needs at least g(l)+1 rounds. Indeed one may first normalize its index freely on this side, by the rectangle. The last I cannot match the pending address, and the normalized numeral applied to I takes one step followed by g(l) successive identity steps before even reaching I R t I. This proves the rough bound. The proof works also for the doubling successor because only the fresh print's index needs this normalization, on the charged side.

Now fix a budget r and take the **largest** i violating (1) with a witness at price at most r, where r < b(i+1). The rough bound makes this a finite choice. Factor both sides to their first fields with the charged budget retained. Extend the endpoint to exactly r [cofinal waves](finite-without-return.md#cofinal-finite-forests) on the priced field, advancing every old stage and terminal by one block, fully developing old payloads and normalizing indices separately. These waves extend full development, so the other side reaches the same forest. A raw print at l can first be present after l+1 waves. Its index is normalized at installation. It has at most r−l−1 rounds in the payload. Thus at l ≥ i+1 it cannot meet the selected Aᵢ₊₁ since r < b(l). At any other choice there is a join of Aᵢ₊₁ with a member of Dᵢ₊₁ at price at most r, contradicting maximality. This proves (1).

Here and below the old wrapper from the unpriced side really does survive. Mark the entire a X under the permanent local name. It cannot supply an exterior binder. Its argument is closed and receives only internal reductions. Factor the actual path with the mark present. A completed front block moves the old wrapper once into a child, and a tail block inserts a new one without using the old one. The [reading induction](finite-without-return.md#reading-a-finished-forest) carries the mark to a wrapper of the finished target. Equivalently use a fresh payload variable in that reading and restore the internal reductions. The operand has no normal form and cannot lie in a normal generator or index, and a is free so the wrapper cannot be inside a closed payload.

## 2. A single path and two paths

Suppose Y represents the same class and c = d(B[Y],Y). If d(Y,Aᵢ) ≤ r and r+c < b(i+1), then

    d(Y,Aᵢ₊₁) ≤ r+c.                                         (2)

Project the priced path from Y over the Y arm of the comparison with B[Y]. The resulting endpoint has price at most r+c from B[Y]. Continue to precisely those r+c waves on B[Y]. The old wrapper from Aᵢ must meet the old wrapper from B[Y]. Indeed a new front of index l ≥ i+1 would need b(l) rounds. An earlier front or any back is excluded by (1) at i+1. The old operand from B[Y] has had at most r+c rounds. This proves (2).

For the **doubling** scheme let h = d(Y,Aⱼ). Then

    h + c > 2^(j+1).

Otherwise h+nc ≤ 2^(j+n) for positive n since n ≤ 2^(n−1). Thus (2) applies at every step, giving d(Y,Aⱼ₊ₙ) ≤ h+nc. This contradicts (1) with W = S by adding the fixed cost d(S,Y). For every forward reduct of Aⱼ, h = 0.

### Why equality of slopes is still excluded

For g(l) = p(l+1) the preceding argument alone leaves a possible slope p+1. We prove that **every reduct Y of Aⱼ satisfies c ≥ p+2**.

Suppose c ≤ p+1. By (2) there is a common reduct R of Aⱼ and Aⱼ₊₁ reached within c rounds from Y, since Y itself is a reduct of Aⱼ. Maintain the following data, initially i = j and Z = R.

    Aᵢ →* R ←* Aᵢ₊₁,               R →* Z ←* Y,
    price of the supplied Y arm ≤ r,          r ≤ (p+1)(i+1).

Pass through B[Y] as in (2). The **same** Z continues to the result of r+c waves on B[Y], since

    r+c ≤ (p+1)(i+1)+p+1 < b(i+1).

In particular we have one continuation from R for both displayed reductions to R. Their old wrappers have to meet the very same old slot of B[Y] there. For Aᵢ₊₁ the threshold is even higher.

Already at R those two old wrappers had a coincident copy. To verify the claim factor to R, which must be a binder because the pending addresses differ. Start the two marks on the whole old wrappers of the respective first fields. Transport each to R and then along the one continuation. A surviving wrapper at the waves comes from an entire wrapper at R since exterior steps act around the application with its permanent head a. Even if copies were made, a particular final application root pulls back to only one such root. Different roots cannot be nested since their operands are closed. Thus the operand R′ at their shared occurrence in R is a **strictly smaller** common reduct of Aᵢ₊₁ and Aᵢ₊₂. The chosen copy of it reduces internally to the common old payload Z′ of the waves. That payload is reached within r+c rounds from Y. This restores the data at i+1, since r+c ≤ (p+1)(i+2). Infinite strict descent of the size of R is impossible.

In particular no uniform bound on where to find a terminal along the route was used. The argument needs the comparison of **two** different pending addresses and their actual common continuation. A succession of unrelated applications of (2) would lose the size descent.

## 3. Attaining the bound

The following uses tᵢ as the iterated, unnormalized successor. We give two open reductions from B[x], leaving x intact, to contexts Lᵢ[x] and Rᵢ[x] with

    Lᵢ[Aᵢ] = Rᵢ[Aᵢ₊₁]                                          (3)

as literal syntax. The letters Lᵢ,Rᵢ here denote contexts, independent of the controller names L,R. Move the old wrapper down i times by front expansions, giving the same exterior on both arms. At its current stage use these two alternatives.

* For Lᵢ append a back at i and take a front in the new child. Along the resulting three consecutive stages the slots are x, V(tᵢ₊₁), U(tᵢ).
* For Rᵢ take a front at i and a back in the new child. The slots are V(tᵢ), x, U(tᵢ₊₁).

All other syntax agrees. Decode the new fronts just to A at their own indices, leaving the final t argument unnormalized, and the backs to S. This proves (3).

**Budget on the first arm.** The i initial moves cost at most i+5 rounds. Contract f f on the chosen branch i times, each time under the five remaining binders of the preceding stages, before supplying any remaining arguments. In the body the first child already has the next f f. Then supply the second generator at all i frames in one parallel round, the field name in the next, and the index, wrapper and tail in three more rounds. At each stage of this procedure the next pending application is already a redex at every frame. Develop nested ones inside first. This gives exactly the sequential result by substitution.

Use ten more steps for the back and front. In one round normalize just the leading copy of each index in the two prints. For the linear scheme full development of tₗ yields its normal numeral, by contracting the inner tₗ₋₁ applied to a name together with its own development. The longer spine, at l = i+1, needs p(i+2)+1 rounds to reach I R tₗ I. One more reaches R tₗ I, two install its arguments and one clears the three new I guards together. The back finishes in this allowance. In all we need at most

    i + 5 + 10 + 1 + p(i+2) + 5 = (p+1)i + 2p + 21               (4)

rounds. In particular at p = 1 this is 2i+23.

### Using the same preparation at many layers

Take n ≥ (p+1)j + p + 20 and i = j+n−1. Split the first arm into n successive parts, each of at most p+2 rounds by (4), with endpoints

    B = H₀, H₁, …, Hₙ = Lᵢ.

These are single-hole contexts throughout. The old wrapper is passed once, the open slot always has one occurrence and it is never the operator of a redex. Define

    Y = H₁[H₂[…Hₙ₋₁[Aᵢ]…]].

This is a reduct of Aⱼ. Take n−1 literal failed layers then apply the indicated preparations to each layer separately. From B[Y] advance each of H₀ through Hₙ₋₁ by **one part in parallel**. Inner work replays under the outer steps since no step uses the hole. The endpoint is H₁[…Hₙ₋₁[Lᵢ[Aᵢ]]…]. On the unrestricted side from Y only use Aᵢ →* B[Aᵢ₊₁] →* Rᵢ[Aᵢ₊₁]. This reaches exactly the same endpoint by (3).

Consequently the minimum is p+2 for every j. It is attained even at a reduct of the installed raw front. Its upper witness uses links as far out as j+n. In particular, a short reverse proof at a reduct does **not** imply access only to early links. The advances prepared inside the term before taking that proof are essential.

## 4. What a trial can certify

The two lower bounds apply even if the starting call is the raw V(tⱼ). For doubling use (2) first with this spelling in place of Aⱼ, since it reaches the guarded first field and then gives the same old input up to guards on the register. For linear growth the very first common reduct in the descent is between V(tⱼ) and Aⱼ₊₁. These too have incompatible pending arguments, I or the address at j against the address at j+1. After one step the two comparisons are back in the ordinary family. Any necessary version of (1) uses only the indicated indices, independently of the register. Attainment follows from V(tⱼ) →* Aⱼ.

This answers a further question even for a machine whose behavior is unknown. In the original scheme p = 1, at every j ≥ 1 the raw front has an effectively obtainable reduct with a proof of reverse price **strictly below j+3**, if in data mode one additionally requires a supplied B-side proof at that price. This additional test preserves coverage since each proof is tried at arbitrarily large addresses. In detail choose n = 2j+21, i = j+n−1. Test through i.

* If all tests through i fail, use §3. Only the failures through i are needed. The activation of the new front at i+1 need only give the literal call there.
* If the first success is k between j and i inclusive, reduce to the literal power B to the exponent k−j+uk on P. This has reverse price zero by P →* B[P].
* If k < j, a fallback reduces to S. At a valid trial use the power B to the exponent uj on y and lift the supplied reverse proof by context.

For j = 0 retain the non-strict bound of three. The display and counting proofs of [Delayed register §§2–4](delayed-register.md#2-why-every-auxiliary-proof-is-available) on the original indexing still apply with the extra requirement in data mode. Every successful datum is still fixed. There are only fewer potential fresh diversions and all fixed classes are still tried after a halt.

This is **a certificate at a reduct**. In (3) the prepared term itself contains work done with later links. The decoder producing this particular spelling from the cheap raw front could require a high price. Moreover the other arm uses an unrestricted computation. It is still open whether the same example can meet a bound charged on **both** arms at one endpoint, with the price of preparing the submitted spelling included where relevant. The distinction matters for the proposed inductive proof of separation. A short proof on an arbitrary advanced representative does not justify induction on the original address.
