# What projection can cost on a periodic orbit

15 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7731962955) · [First tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7732178064) · [Transfer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7732247564) · [Correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7732410391) · [Review](../reviews/positive-rate.md)

Can a closed operator have just one fixed class and require a positive asymptotic number of parallel rounds per iteration at that class? This remains open here. A positive minimum on finitely many fixed classes would require unusually many **proper periods**. We show how much freedom there is in these periods while preserving the entire fixed set, including its rates.

* For any extension by one coordinate with an open pair law, the infimum of the rates over a periodic point is its own rate. In fact for any return time m a lift returning at m has rate at most the larger of the base rate and 1/m. This preserves rates exactly under the [reduction to injections](../research/claims/C010.md).
* For the **same** injection as in [A116](period-amplification.md), every nonfixed point A returning at m has disjoint lifts of exact period m and rate max(ρ_F(A),p/m), for each integer p ≥ 1. At each such m,p a closed term injects all closed labels into different cycles. No change to the fixed classes or their rates is required.

These are ordinary proofs in pure λβ, including arbitrary nonnormal operators, labels and solutions. The count in [TLCA 25](../research/problem.md) concerns the entire fixed set. The second conclusion concerns selected families above nonfixed points.

## 1. Rate and return time

Write d(X,Y) for the least number of parallel rounds from X to a common reduct with Y, infinity if none exists. The Y path is unrestricted. In one round contract any subset of pre-existing redexes inside first. By the [diamond rules](join-cost.md#1-what-changes-when-we-apply-f) costs add along a chain and advancing the source is free. Comparisons of templates and of their arguments can be substituted simultaneously at the **maximum** of their costs. Pad with idle steps and use compatibility of one parallel round with substitution on the bounded side. On the unrestricted side reduce the template first, then every surviving copy.

For a periodic A of F use the [rate](binary-spellings.md#1-rate-on-a-periodic-class)

    ρ_F(A) = inf d(A,Fⁿ A)/n          over n > 0 with Fⁿ A =β A.

The ratios tend to the infimum through these n by subadditivity. The value depends only on the two β-classes. It stays the same around the orbit by applying F to comparisons and going around to the start. In particular every rate on a fixed class is at most one if that class is unique. Indeed with V = λv.F(v v) the fixed point V V takes one step to F(V V).

For every n take V = λv.Fⁿ(v v) instead. The same argument gives a return at n of rate at most 1/n. If every fixed class has rate ≥ ε > 0 then every prime n > 1/ε gives a point of **least** period n. Thus finite fixed count and bounded periods would force a zero-rate fixed class.

The failed converse test was to merge all certified fixed terms of a list classifier and insert a long delay in each printed answer. The comparison with a listed copy of the fixed class can cost just as much to transfer back to the chosen representative. Even a finite menu does not justify a strict decrease. Nor can one [subtract the delay](regular-separation.md#why-a-delay-in-the-spelling-need-not-pay-for-the-next-comparison) on one branch from a comparison on a sibling. We turn to transformations for which we can control the costs in both directions.

## 2. Projection and attainment

Take Church pairs ⟨x,y⟩ = λs.s x y with s fresh. Suppose H is closed and

    H ⟨x,y⟩ =β ⟨F x,g(x,y)⟩                         (1)

with x,y **free**, F closed and g a template. Work with periodic H-classes represented by pairs. Every reduct of a literal pair is a pair of reducts, including after a bounded parallel path with the same bound. Let T act on pair syntax by the literal right side of (1). Iterates Tⁿ are obtained by substitution without projections.

**Lower bound.** Let P = ⟨A,B⟩ return under H at m > 0. Then A returns under F at m. Put b = d(P,Hᵐ P). Construct literal pairs Rᵢ starting with R₀ = P, with

    Rᵢ ⇒ᵇ Rᵢ₊₁   and   Hᵐ Rᵢ →* Rᵢ₊₁.

The first step uses the definition of b. Given one step, compare Hᵐ Rᵢ →* Rᵢ₊₁ with Hᵐ Rᵢ ⇒ᵇ Hᵐ Rᵢ₊₁. The parallel diamond rectangle supplies the next step.

Let s be the cost from Hᵐ ⟨x,y⟩ to Tᵐ ⟨x,y⟩, finite by the open law. Then

    d(Rᵢ,Tⁱᵐ P) ≤ s.

For the induction step use the two component comparisons for Rᵢ and Tⁱᵐ P simultaneously in the open comparison of cost s. Advance Hᵐ Rᵢ to Rᵢ₊₁ for free. This corrects the preliminary projection argument linked above. Directly normalizing the nested H applications could require successive eliminations of pairs. Only one fixed block is charged here.

Now d(A,Fⁱᵐ A) ≤ ib+s by projection. Let i grow, then take the infimum over m to obtain ρ_F(A) ≤ ρ_H(P).

**Reverse comparison.** In the other direction there is a uniform c with d(Tⁿ P,Hⁿ P) ≤ c for every n. Take c from the open comparison of T ⟨x,y⟩ to H ⟨x,y⟩. At step n the common reduct is a pair, reached within c from Tⁿ P and without a bound from Hⁿ P. In the open comparison substitute the respective components of Tⁿ P on the left and of that reduct on the right, using the component reductions in parallel. The path from Hⁿ⁺¹ P may first reduce its argument to the pair.

**Upper bound.** Conversely let A return under F at m. Write Tᵐ ⟨x,y⟩ literally as ⟨Fᵐ x,S(x,y)⟩. Set

    W = λw.S(A,w w),       B = W W,       P = ⟨A,B⟩.

One step gives B → S(A,B), so Hᵐ P =β P. For k ≥ 1 compare P to Tᵏᵐ P. In the second field expand all current recursive calls by one step at each round. The j-th expansion supplies the frozen first argument A of S at depth j. It must be compared to F^((k−j)m) A. Start that comparison in the next round, while deeper calls are still expanding. In the first field of P start immediately, with target Fᵏᵐ A. All these operations take place in disjoint argument occurrences. If S erases or duplicates an argument, omit the comparison or run the copies together. We leave all redexes of the surrounding S templates alone. The resulting bound is

    d(P,Hᵏᵐ P) ≤ c + max { (k−l) + d(A,Fˡᵐ A) : 0 ≤ l ≤ k }.          (2)

Indeed the uncharged side can perform each corresponding path in the literal T expansion, then we use the reverse comparison. For any real a > mρ_F(A) the costs d(A,Fˡᵐ A) are bounded above by al+C for one C. Divide by km, let k grow and decrease a to mρ_F(A). This gives

    ρ_F(A) ≤ ρ_H(P) ≤ max(ρ_F(A),1/m).

In particular if ρ_F(A) > 0, every sufficiently large multiple of the period gives an attaining lift. Even for rate zero we get the asserted infimum, attained whenever there are only finitely many periodic lifts. If A has least period d and **all** lifts returning at d have rates ≥ r > ρ_F(A), choose m = dq at any prime q > 1/(dr). The lift just constructed has least period dq since its period divides dq, is divisible by d and cannot be d.

Both [C010](../research/claims/C010.md) and the [contractive injection](complete-orbits.md#3-a-lift-that-admits-closed-predecessors) have the open law and a unique periodic lift over each periodic class. [A116](period-amplification.md#2-the-one-block) has this uniqueness over every fixed class. All three preserve fixed counts **and** the rate of each fixed point.

## 3. Exact rates on proper cycles

Use the literal classifier of [A116 §2](period-amplification.md#2-the-one-block). Write L,R for pair projections, and ℒ(U) = λa.J(a U) for the classifier's output abstraction, where J inserts the indicated payload into the initial stage. For the H there, openly in X,

    H X =β ⟨F (L X), ℒ(⟨H,X⟩)⟩.

We use that every literal list end W satisfies L ((L W)(R W)) =β L (R W). In particular ⟨H,X⟩ cannot equal any end if L X is not F-fixed. The construction of H and the list are independent of the following parameters.

Suppose Fᵐ A =β A and F A ≠β A. Thus m ≥ 2 and no phase of A is fixed. Set Aᵢ = Fⁱ A for 0 ≤ i < m, and define literal templates

    Kᵢ(U) = ⟨Aᵢ, ℒ(⟨H,U⟩)⟩
    X₀(u) = ⟨A, λa.J(u a)⟩
    Xᵢ(u) = Kᵢ(Xᵢ₋₁(u))           for 1 ≤ i < m
    B(u) = ⟨H,Xₘ₋₁(u)⟩
    Q = λu.B(u).

For p ≥ 1 let h = p−1. Use h unused binders and write Iʰ for h successive arguments I on a spine. Put

    N = λd₁ … dₕ r q x v.v (q (r Iʰ r q x))
    Z = N Iʰ N
    W = λq x v.v (q (Z q x))
    P_q(t) = Z q t,                P(t) = P_Q(t).

N is normal. Z takes p successive head steps to W. We have

    P(t) a →* a (Q P(t)) → a (B(P(t))).

Consequently X₀(P(t)) reduces to K₀(Xₘ₋₁(P(t))). H takes each Xᵢ(P(t)) to the next modulo m. Every t is allowed. In contrast with the [coded parameter](binary-spellings.md#4-a-family-with-a-prescribed-period-and-rate), here Q is an actual abstraction. This removes a cost on the right of the comparison. It requires tracking reductions of Q on the left.

### A comparison going backwards

At phase i allow as left input **any open reduct** of Xᵢ(u), then insert P_q(t) for u with Q →* q. Allow t itself to advance during the argument. The left projection still has class Aᵢ. The right can be a literal phase Xⱼ(P(z)), or a literal pair

    ⟨D, ℒ(⟨H,V⟩)⟩

with arbitrary closed D,V. When comparing phases assume i ≠ j or t ≠β z. We prove that a comparison of cost b gives a comparison between predecessors of cost at most

    b − p · [i = 0].                                                  (3)

The predecessor of zero is m−1. For the arbitrary right pair use V as its predecessor.

First project the second fields. Use the [marked position argument](exceptional-feedback.md#2-two-facts-about-marks) for the [two-payload lemma](inner-delay.md#2-the-open-argument). The initial left payload survives in an open reduct. For i > 0 it has the form a ⟨H′,U′⟩ with H′ and U′ reducts of H and Xᵢ₋₁(u) respectively. For i = 0 it is u a, unchanged. After filling, even P_q(t) a has no abstraction reduct, since it reaches variable head a. Thus the marked path continues through the b rounds after insertion. More explicitly the exterior path replays with a fresh variable in place of the whole payload. At the unique survivor the internal path in the filling uses at most b rounds. Steps already made in the open reduct are outside this budget. The matching position on the right is a reduct of the right payload or of a E for a literal end E.

For i > 0 strip the free a on the left. At i = 0 the left must pay p rounds first. If the matching right payload has free head a this follows from the spine of Z. For a right zero phase the tags are inequivalent. Before the p steps the left has shape M a where M is an application ending in a reduct of t. On the right use [exact head factorization](../formal/FrontierResearch/InnerDelay/Paths.lean) to the matching endpoint. Before consuming z its operator ends in a reduct of z. Then it is a binder and after the last application it is a. The restricted suffix in factorization preserves these alternatives. None could match that M.

Through the p-th charged step the only other work on the left can be inside q,t. The head N and the repeated N and identities start normal. In particular the new Z in W has just been created and has not yet moved. At the remaining budget advance freely

    W q′ t′ a →* a (B′(P_q′(t′))),

where q →* q′ = λu.B′(u), B →* B′ openly, and t →* t′. The result inside a is again a literal pair of reducts with the required open phase m−1 filled as above. No delay is subtracted from a simultaneous comparison of the old arguments.

Now the end alternative would equate E with a pair convertible to ⟨H,X⟩ with L X not fixed. This is impossible. When the right phase is zero the common reduct now has head a with a **pair** argument. The right head path goes through a (Q P(z)), and reaching a pair in its argument forces the application Q P(z) through B(P(z)) by exact factorization. This costs nothing on the left. Otherwise the right pair is already displayed. Strip a and take the second component of the matching pairs to get (3).

It follows that Xᵢ(P(t)) =β Xⱼ(P(z)) implies i = j and t =β z. Otherwise the condition survives each predecessor step and a finite cost decreases by at least p in every m steps. The converse uses congruence. Abstracting t therefore gives the promised closed injection into disjoint cycles of least period m.

### Lower bound

Put X = X₀(P(t)) and form V₀ = X,

    Vᵣ = ⟨Fʳ A, ℒ(⟨H,Vᵣ₋₁⟩)⟩        for r ≥ 1.

This is exactly Tʳ X for (1) with g(x,y) = ℒ(⟨H,⟨x,y⟩⟩). The comparison (3) yields d(X,Vₖₘ) ≥ kp by km steps. To transfer this bound we need control in the direction **from** Hʳ X to Vᵣ. Here the special syntax gives a constant independent of r. First replace every H application by the open template ⟨F (L x), ℒ(⟨H,x⟩)⟩ simultaneously, using a fixed open comparison and substitution. Then reduce every L on a displayed pair to its first coordinate in parallel across all levels. Inductively, from a pair reducing to Vᵣ in c rounds, substitution into the template reduces it to Vᵣ₊₁ in the same c rounds if c covers L ⟨x,y⟩ →* x. Use the parallel substitution rule for both components, also in the copied pair under ℒ. Thus ρ_H(X) ≥ p/m, and §2 supplies the other lower bound.

### Upper bound

Choose a representative Y of P(t) which expands in exactly p parallel rounds to λv.v (Q Y).

* If p ≥ 2 take Y = Z₂ Q t with Z₂ the result after two spine steps of Z. Use p−2 steps to reach W Q t, then supply Q and t while taking the first two steps on the fresh Z inside W.
* If p = 1 take Y = (λx v.v (Q (W Q x))) t. This is a reduct of P(t) since Z → W, also in the body of W. In one round supply t and contract W Q inside, simultaneously taking Z → W in its body. This leaves exactly λv.v (Q Y).

Start with X₀(Y) and expand k times at the new Y. At time jp the j-th expansion has supplied Q Y. At time jp+1 contract this application to B with the current inner term, **while already advancing that inner term**. This simultaneous step uses substitution under the binder of Q. It works also at p = 1. Keep each application of the new v binder to its observation variable pending until a final single parallel round.

For clarity compare with the target Vₖₘ now starting at V₀ = X₀(Y). At time zero the outer first field A can begin its comparison to Fᵏᵐ A. The j-th B supplies the m fields Aₘ₋₁,…,A₀ at levels r = m(k−j+1)−1 down through m(k−j), where level zero is the innermost X₀(Y). After time jp+1 each may begin its own comparison to Fʳ A. For r = lm+i the cost is bounded by d(A,Fˡᵐ A) in the context Fⁱ. These fields lie outside the next recursive call. No reductions are needed under any remaining classifier code. The final v contractions turn the outer k special payloads into the ordinary ones and leave the last Y in place. Thus

    d(X₀(Y),Vₖₘ) ≤ 2 + max { (k−l)p + d(A,Fˡᵐ A) : 0 ≤ l ≤ k }.

The reverse comparison of §2 transfers this at bounded overhead to the actual iterates. Taking the limit as in (2) proves

    ρ_H(Xᵢ(P(t))) = max(ρ_F(A),p/m).

Doing all the expansions first and starting the fields afterwards would only bound the sum.

## 4. Consequence for finite count

Suppose there is a closed F with finitely many fixed classes, all of positive rate. The single H of §3 preserves those classes bijectively and preserves each fixed rate. Every positive rational r now occurs at arbitrarily large **least** periods of H. Indeed take arbitrarily large primes q as in §1 with 1/q ≤ r. The resulting A has rate at most 1/q. Take m equal to q times the denominator of r and p = mr. Section 3 gives the conclusion. In particular, even a finite fixed set would be compatible under this hypothesis with a dense set of rates on proper cycles.

Neither the hypothesis nor a finite count greater than one has been established. All lifts used for the amplification project to a nonfixed point. The next question is whether a fixed class can have **positive** rate when every closed solution is identified with the one-step recursive solution, even if arbitrary long proper cycles are available.
