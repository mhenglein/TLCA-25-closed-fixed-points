# Every spelling of the binary operator can give the same fixed point

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7721674692) · [Rate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7721700560) · [Periodic inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7721717623) · [Cycles](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7721750465) · [Review](../reviews/binary-spellings.md)

There is a closed injection C on closed β-classes with the following properties.

* **Every** binary point of [A151 §2](regular-separation.md#2-fixed-points-indexed-by-binary-words) gives the same class A, for every word and all closed exits, using the literal code of **any** G =β C. No bound or enumeration restriction on the spellings is needed.
* Every program passing the [two divergent tests](closed-choices.md#1-which-programs-agree) gives A at C. This includes all fixed-point combinators.
* A belongs to the image of a closed injection of **all** β-classes into the actual fixed set. Hence no partial computable β-invariant classifier total on that set separates A from any other class in this image. There are also infinitely many disjoint cycles of each positive period.

These are ordinary results in finite pure λβ. In particular even providing two inequivalent solutions as the exits does not make the binary family exhaustive. The construction uses the cost of comparing a periodic point with its own iterates. The [original problem](../research/problem.md) remains open.

## 1. Rate on a periodic class

Write d(U,V) for the least number of parallel β-rounds **from U** to a common reduct with V, or infinity if there is none. The other path is unrestricted. In a round contract any subset of existing redexes, inside first. We use the [parallel diamond rules](join-cost.md#1-what-changes-when-we-apply-f). Costs add along a chain, advancing the source by any reduction is free, advancing the target by r rounds costs at most r extra. A comparison inside a context keeps the same upper bound.

For a periodic point X of a closed F define

    ρ_F(X) = inf { d(X,Fⁿ X)/n : n ≥ 1, Fⁿ X =β X }.

This is a nonnegative finite real. Along multiples of the period the ratios converge to their infimum. Indeed the numerators are subadditive by chaining in a context. Divide a long length by any fixed return length and bound the finitely many possible remainder costs.

This number depends only on the β-classes of X and F. Changing X costs at most the sum of two fixed conversion costs, independent of n. For F take a fixed join of F with its replacement. Reach the corresponding nested expression on each side with a cost bounded by the cost for just one copy. Parallel reductions compose under simultaneous substitution in the same number of rounds, padding by idle rounds. In particular this works for iterates of **open templates** equal on a free input, even if that input occurs several times. We can use literal iterates Lⁿ(X) in place of Cⁿ X for C = λx.L(x), since all wrapper contractions take one parallel round together.

For any rational B > 1 we first build C with exactly one periodic class of rate less than B. This class A is fixed and has rate zero. For each m ≥ 1 and integer p > 4 with p/m ≥ B, we get a closed injection into classes of exact period m and rate p/m with distinct orbits. Thus every rational rate ≥ B occurs, scaling numerator and denominator together if necessary. An extra branch in §6 gives the injection through A itself, with the same conclusions for a computable cutoff B exceeding any prescribed bound.

## 2. The short computations

The following estimates are for arbitrary F, before building C. They include nonnormal inputs.

Take a binary word s, any closed exits and any G =β F. Use the literal terms of A151 including the code of G. With T = Vₛ Vₛ Wₛ put

    U(z) = ⟨Lₛ,z⟩ Wₛ.

One contraction of Vₛ Vₛ gives U(T), and U(z) =β F z with z free. In n rounds expand only that seed, always taking the new copy inside every previous context. This gives Uⁿ(T). Now use a single open join of U(z) with F z simultaneously at all layers. Its left cost b can depend arbitrarily on G, the exits and s, but is independent of n. Hence d(T,Fⁿ T) ≤ n+b and ρ_F(T) ≤ 1. The same proof works for any T reducing in a rounds to U(T) for an open template U(z) =β Fᵈ z, giving rate at most a/d. If U duplicates its input expand the copies together.

In particular take V = λv.Fᵈ(v v) and X = V V. One step gives Fᵈ X, so X is periodic and has rate at most 1/d. This alone would not imply fixedness. The construction below makes it fixed for every d ≥ 1.

The distinction from the [failed delay estimate](regular-separation.md#why-a-delay-in-the-spelling-need-not-pay-for-the-next-comparison) is important. Work inside different layers can overlap. The bound here uses that overlap explicitly, without subtracting a delay from the cost of comparing the unchanged next argument.

## 3. One list for every short return

Use [C021](../research/claims/C021.md) with Scott indices, Scott successor and constant zero partner. Write L(X) for the literal abstraction at X and C = λx.L(x). All actual ends E n and E (partner n) have the same C-image modulo β.

As in [A151 §7](regular-separation.md#7-one-answer-for-every-word-and-every-pair-of-exits), take E = Θ (M ⌜M⌝) with Turing's Θ and the syntax numeral of the finite program M. The head computation supplies M with that numeral, the literal E and the current index. Thus it can use C and L literally via substitution of E and compute their syntax from the numeral. This is ordinary self-reference on finite text. None of the checks requests a solution list, a rate oracle or a quotation of an unknown λ-value. The program uses the following branches, enumerating all finite records by natural numbers.

1. Check a certificate of the two tests of A108 for Y. By head steps reach Y′ C with Y′ convertible to Y, using the literal C. Invalid records can always use Θ as Y. Keep this branch at index zero.
2. Check closed syntax X, integers n ≥ 1, i ≥ 0 and a certificate

       d(X,Lⁿ(X)) ≤ i < Bn.

   This means finite scripts reaching the same endpoint, with the left path bounded as indicated. It certifies return, regardless of the least period. Use the printing rule below. A failed check uses the default of branch 1.

The test in branch 2 covers every representative of every periodic class of rate less than B, by §1 and the strict inequality. Use an ordinary evaluator R for syntax numerals with **forward** reduction R(ē) →* X for the syntax number e of X. For instance compute the normal SKI tree code and use [C003](../research/claims/C003.md). The code calculation reaches the exact normal code by confluence. Use a canonical numeral for the syntax number, constructed before entering the printer by the [Scott accumulator](regular-separation.md#the-list). Write Q₀ for this literal evaluator application, and c₀ for a finite cost from Q₀ to X, obtainable by search.

Choose q with r = qn ≥ 2 and c₀ + qi < Br. Print

    L^(r−1)(Q₀).

This is literal at the first abstraction. With the numeral for r−1 as counter, use a tail recursion on a Scott number v and accumulator y,

    Θ (λf v y.v y (λw.f w L(y))).

The displayed L(y) is the literal template with the supplied E. Start with Q₀ untouched. Each successor adds one literal L around the accumulator. Zero returns it. The numeral and record calculations select their branches by head steps before entering the accumulator. In particular c₀ does not depend on q. This dependence would be unsafe if the evaluator were supplied the unevaluated address computation.

**Common answer.** Write A for the common C-image of the ends. In branch 1 every Y C equals A. Indeed by [A108 §2](closed-choices.md#2-why-the-tests-can-be-repeated) the open expression Y f reaches f u(f) by weak head steps, and λf.u(f) passes the same tests. Hence Y C = C(u(C)), with u(C) an end up to β. In particular A = Θ C is fixed. In branch 2 the C-image of the printed end equals Lʳ(X) = X, so X = A. Then the end itself equals A. This includes the default and partner cases. Every periodic class of rate less than B therefore equals A. Applying §2 at arbitrarily large block sizes gives ρ_C(A) = 0. All literal list links are now between convertible terms, so [the exact kernel theorem](../research/claims/C021.md) gives injectivity of C on **all** closed classes.

**Cost at the ends.** Use the [A136 step](inner-delay.md#1-the-test) W ↝ⱼ Y if the first abstraction reached by weak head reduction of W compares to L(Y) at left cost at most j. Every end has an infinite path on which the sum over each nonempty initial segment of length l is at most bl for some b < B, possibly depending on the starting end.

For branch 1 apply A108 repeatedly at a free f, starting with Y′ f. Substitution of C exposes a literal L of the next specialization on the head path. All prices are zero. For branch 2 use r−1 zero steps down to Q₀. The last step returns to the **original end W** at cost at most c₀+qi. Indeed Q₀ reduces to X and X compares to Lʳ(X) at cost qi by chaining the given comparison. On the uncharged side L(W) reduces to Lʳ(X). Advancing Q₀ to its first abstraction is free, since Q₀ is fixed up to conversion to A. Repeat this cycle with b = (c₀+qi)/r. This argument requires the prefix bound starting only at the actual end. It would be wrong to assume the same bound starting at Q₀.

## 4. A family with a prescribed period and rate

Use the notation of [A151 §8](regular-separation.md#adding-ends-without-losing-the-other-fixed-classes). In L(X) the initial payload under λa is a X. Write H(P) for the same literal abstraction with payload P a. The [two-payload comparison](inner-delay.md#2-the-open-argument) has the following consequence. In a directed comparison of these literal outputs we can compare the left payload at no greater cost either to the right payload or to a W with W a literal list end. This is a statement under the binder at a fresh variable a. The right input can use either kind of payload.

Take m ≥ 1, p > 4 and R = p/m ≥ B. Put h = p−1. Code the closed term

    λu.L^(m−1)(H(u))

as Q by putting a variable j in front of every application and abstracting j, as in A151. Let J = λu v.u v and D(q) denote the literal q J. Thus D(Q) U reaches L^(m−1)(H(U)) in four parallel rounds or fewer. Substitute J, contract the first application of each J simultaneously, then its second, then supply U. No work in U is needed. Take I = λx.x. Use arbitrary closed labels t.

    G = λr q x v.v (D(q) (r Iʰ r q x))         N = G under h unused binders
    P(t) = N Iʰ N Q t                           X(t) = H(P(t))
    Xⱼ(t) = Lʲ(X(t))                            0 ≤ j < m.

The notation Iʰ on a spine means h successive arguments. G, N and Q are normal. The head steps take P(t) a to a (D(Q) P(t)), so X(t) reduces to Lᵐ(X(t)). C takes phase j to phase j+1 modulo m. We will prove these phases distinct.

**One step backwards.** The payload at a positive phase j is a Xⱼ₋₁(t). At zero, in a comparison with a W for **any** closed W, the first p nonidle spine steps on P(t) a are compulsory. They consume h unused binders and substitute N for r. Until these steps are spent the only possible other work is inside t. Thus the remaining comparison budget is at most the initial budget minus p, allowing a reduct t′ of t. Advance the left freely to a Xₘ₋₁(t′) and strip the matching a. This argument uses a new literal recursive call after the p steps. It does not restore the old t at zero cost.

Given a comparison Xⱼ(t) to W at cost i and a step W ↝ₖ Y, advance W to its first abstraction in the comparison by exact weak head factorization. This costs nothing on the left since the common reduct is an abstraction. Add the price k and use the two-payload result. We obtain a comparison of Xⱼ₋₁(t′), indices modulo m, to Y or to some literal end. The cost is at most i+k minus p if j = 0, at most i+k otherwise. Hence the quantity

    cost + jR

increases by at most k−R in either case, since p = mR.

**No phase meets an end.** Otherwise minimize that quantity over comparisons at all phases and all labels against literal ends. A minimum exists since the nonnegative costs have common denominator m after weighting. Follow the given path starting at the minimizing end. After l steps the quantity is at most the original minimum minus l(R−b). A hit on a literal end contradicts minimality immediately. Otherwise continuation is possible for every l, eventually giving a negative bound. This proves the claim at every phase, including the one reached just after the p forced steps.

**Exact rate.** For k ≥ 1 we have

    kp ≤ d(X(t),L^(km)(X(t))) ≤ kp+7.

For the lower bound apply the backwards calculation km times to the literal L layers on the right. A literal-end alternative is impossible at **any** phase. The left tag may advance while the right tag is unchanged. Exactly k visits to zero charge p each.

For the upper bound keep the final q and x applications pending. In p rounds the part N Iʰ N becomes

    λq x v.v (D(q) (N Iʰ N q x)).

Repeat inside that body, always on the new N Iʰ N. After k repetitions use one parallel round for all k applications at the q binders and a second for the x binders. Nested substitution propagates Q and t through the entire finite chain. The result inside H has k nested operations λv.v (D(Q) (−)) above P(t). Decode and supply the arguments simultaneously throughout, at most four rounds. Now each such v binder is applied to the observation variable of its own H. One parallel round changes all k enclosing H layers to L with the corresponding contents. The k blocks have m layers each. This gives the stated endpoint, including the final untouched X(t). Thus ρ_C(X(t)) = p/m by §1. Applying a fixed power of C preserves the same upper bound on rates by congruence. Going the rest of the way around the cycle proves equality at every phase.

## 5. Distinct phases and labels

Suppose Xᵢ(t) and Xⱼ(u) agree, with different indices or inequivalent labels. Use any finite left comparison cost. The payload comparison must be direct since the other alternative makes the preceding left phase equal to a literal end.

At i = 0 the left must pay p again. A positive phase on the right forces this immediately. If both indices are zero, the tags are inequivalent. Before the p steps the left has shape M a, with M an application ending in a reduct of t. Factor the right reduction to the exact endpoint. Before consuming its tag the right operator ends in a reduct of u. Afterwards it is a binder or the free a, including after any restricted suffix. None of these can match. Thus the p steps are forced.

After advancing the left to variable head, the right when j = 0 must have passed through a (D(Q) P(u)) on its head path. Strip a and advance D(Q) P(u) on the **right** for at most four extra rounds. Positive phases on either side just cancel a. This gives a comparison at both preceding phases with cost at most

    old cost − p · [i = 0] + 4 · [j = 0].

The label inequation, when needed, persists under reduction. After m steps the cost has dropped by at least p−4 > 0. Iteration is impossible. This proves exact period m and disjoint orbits for inequivalent tags. Abstracting t in the displayed terms gives a closed injection since β-congruence gives the forward implication. In particular the fixed classes have unbounded rates already at m = 1.

## 6. Including A in an injection

We give a variant with **one** additional literal end form. Use m = 1 and a chosen large integer p₀ with h₀ = p₀−1. We want the end X(I) of §4 at these parameters, without requiring an open cost bound for assembling its code. The following modification keeps the self-reference finite.

In the construction of E let Q′ be the fixed computation of the normal code of λu.H(u) from the self numeral for M. This is a program computing syntax on numbers then decoding it to a normal form. It depends on the text M, without any execution of the list on its own indices. Choose a finite c′ such that D(Q′) U reduces to H(U) in c′ rounds for all U. Compute it by finding a reduction of Q′ to the normal code and adding four. The numerical algorithm can perform this search on the very syntax of Q′, built using the self numeral.

Given a requested rational bound b₀, take an integer B > max(b₀,c′,4) and p₀ > B. The record checker computes these numbers from the self numeral. This determination is well founded. On any valid self text the code operation just writes the finite template containing E, and computing a normal code by evaluation terminates. No code computation needs the value of B. Supply the literal Scott or Church numeral for h₀ by an accumulator, or use the following head calculation with a Church numeral computation l as in [A151 §8](regular-separation.md#adding-ends-without-losing-the-other-fixed-classes).

    U = λu.u I                   K = λu v.u
    G′ = λr q x v.v (D(q) ((l U r) r q x))
    N′ = l K G′                  P′ = (l U N′) N′ Q′ I.

The extra branch reaches the literal H(P′) by head steps with l and Q′ the fixed computations at this self numeral, independent of the index. Under binders it reduces to X(I) at (1,p₀). Alternatively, by head steps l U N′ reaches N′ with h₀ copies of I pending and N′ consumes them to give G′. The Church computation exposes one constructor at a time by weak head factorization at free variables. After substitution these steps leave the recursive copy untouched. In particular P′ a reaches a (D(Q′) P′). Its operator before consuming the last tag ends in I, and afterwards is an abstraction or a. Thus the extra end is fixed, equals its C-image and belongs to A. All arguments of §3 concerning the common answer and injectivity still apply.

In §4 minimize only over t ≠β I, allowing all phases and all literal ends, including the new ones. For an ordinary starting end follow its path as before. At an extra end start at the literal first abstraction H(P′). The literal-end alternative drops the weighted cost by R. For a direct comparison use §5's tag test when the left phase is zero. With a positive left phase the right head is forced anyway. After stripping a, charge at most c′ to return on the right to H(P′), which we include together with the extra ends in the minimum. The weighted cost has dropped by at least R−c′ > 0. This excludes every end at every phase for the indicated labels.

Sections 4 and 5 now give the same rate and period conclusions on these labels. A closed injection using only such labels is obtained by t = Ω z, which never exposes a binder and reflects β by cancellation. At (1,p₀) also allow t = I. Its class is A, while all other tags give distinct classes outside A. This proves the claimed closed injection through A. Composition with any promised classifier gives a total computable invariant on the entire closed β-quotient, which must be constant by [precompleteness](marked-answers.md#2-what-a-classifier-can-see).

## 7. Limit

Every finite fixed set would have bounded rates, just by taking a maximum. A method guaranteed to supply two inequivalent answers at one globally bounded rate cannot succeed even under the promise of infinitely many fixed classes. In particular the unbounded choice of syntax G in §2 does not help. The constructed operator itself has infinitely many fixed classes. No lower bound here forces a second class at an arbitrary operator to have high rate. The identity has infinitely many fixed classes all at rate zero. For the unrestricted problem the sharper question is whether two different fixed classes with bounded rates force a nonconstant closed family of solutions, or another obstruction to actual finite exhaustion.
