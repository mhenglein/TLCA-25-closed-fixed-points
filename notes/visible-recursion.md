# How much recursion does a finite observation need?

14 December 2026 · [Issue 138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7694360387) · [Main results](../formal/FrontierResearch/VisibleRecursion/Main.lean) · [Checks](../reviews/A106.md)

## 1. Two tests for infinity

Suppose the closed operator F has finitely many fixed classes. Let X,Y be any two closed periodic points, possibly of different periods. Fix a closed observer H and a finite head observation v. Measure the least number of parallel β-rounds needed for H X to show v. In a round, contract any subset of the redexes already present, working from the inside out. The [observations](../research/claims/C004.md) can see a binder even if its body diverges. They can also see a variable head and its exact number of arguments, looking inside any of those arguments. A hole asks for nothing.

* **Depth.** If H X shows v in p rounds, H(Fᵏ U) shows v eventually for every closed U once k is large enough. The required k grows sublinearly in p, uniformly over H and v.
* **Time.** H Y shows v too. Along any sequence of such tests for which the minimum time on H X tends to infinity, the ratio of the two minimum times tends to one.

Failure of either test proves that F has countably infinitely many closed fixed classes. In particular, one may [exclude two proposed answers](#6-two-and-three-rounds-per-layer) even when they agree on every finite view and every distinguishing observer on the pair passes [C008](../research/claims/C008.md)'s test for universal generation and nonrecurrence. The argument does not assume that the two points come from fixed point combinators.

Here and below equality of terms means β, without η. Write Ω = (λx.x x)(λx.x x). Let D₁ be the intersection of all finite images im Fᵏ, including k = 0. Put Z in D₂ if for every n some X in D₁ satisfies Fⁿ X = Z. Every point of a complete orbit, in particular every periodic point, belongs to D₂. These are [C013](../research/claims/C013.md)'s hypotheses.

The precise [depth theorem](../formal/FrontierResearch/VisibleRecursion/Transfer.lean) holds for each Z in D₂. For every integer h ≥ 1 there is b ≥ 0 depending only on F,Z,h such that

    H Z shows v within p rounds,   p+b ≤ h k
          ⇒   H(Fᵏ U) shows v eventually for every closed U.              (1)

Taking k = ⌈(p+b)/h⌉ gives the sublinear statement since h is arbitrary. For bounded p it gives a fixed bound. It does **not** give one k for all observations. Every observation at Z is therefore shared by every point of D₁. In particular all of D₂ agree even under arbitrary observers. The implication in (1) contains no time bound on its conclusion.

The [time theorem](../formal/FrontierResearch/VisibleRecursion/Rates.lean) says that for every integer r ≥ 1 there is B depending only on F,X,Y,r such that

    H X shows v within p rounds
          ⇒   H Y shows v within some q rounds with r q ≤ (r+1)p + B.   (2)

Apply both directions to the minimum times, then let r increase. This also rules out bounded times on one side and unbounded times on the other. None of the constants must be known effectively from a promise of finiteness.

## 2. A collision with a controlled finite approximation

Say S has the following two properties at h.

1. S is F-fixed. For each sufficiently large n there is a term M with two slots such that

       M(u,S) = M(S,u) = Fⁿ u       for every closed u.                   (3)

2. For some c ≥ 0, if H S shows v within p rounds and p+c ≤ h k, then H(Fᵏ U) shows v within p+c rounds for every closed U. The same c works for all H,v,p,k.

We first get both at h = 1. Two terms of the [C012 sequence](../formal/FrontierResearch/Probes.lean#L261) must be equal by finiteness. Use one of them as S. The [two-slot theorem](../formal/FrontierResearch/Probes.lean#L344) gives (3), replacing the other term by S by congruence. This uses only closed substitutions.

Here is the extra time calculation. In C012 each recursive call is guarded by a seed R = V V with both halves in normal form. Mark that seed in the original call. A contraction at it creates a new marked seed inside its one unfolding. A parallel round cannot also contract the new seed. It may act elsewhere, including duplicating or erasing marks. Under a binder the marks remain closed.

Replace a mark by j finite unfoldings with the terminal seed replaced by λp.pack(U), where pack(U) = λz.z U. Start with j = k−1 ≥ p. During a successful p-round computation, a contraction at a mark is simulated by doing nothing at that position and decrementing the remaining depth there. This works by literal substitution into the layer. Ordinary contractions replay through substitution, including when a mark is copied. At each moment every surviving mark has at least as many layers left as rounds still required. A seed has an application root with a binder at the head of its spine. It cannot occupy a displayed binder or a displayed variable spine. Therefore the same observation holds at the same cost after replacement.

The initial cut in the decoded term reduces **forward** to Fᵏ U. Each finite unfolding decodes one F, and the terminal packed term decodes one more. Push the p rounds past this reduction by the parallel diamond. Displayed constructors persist under further reduction, so H(Fᵏ U) shows the observation within p rounds. This proves property 2 with c = 1. [Generation.approximate](../formal/FrontierResearch/VisibleRecursion/Generation.lean) proves this last step even without the collision.

## 3. Doubling the number of rounds per iteration

Use Church pairs ⟨x,y⟩ = λs.s x y and projections L,R. Define

    G z = ⟨R z, F(L z)⟩,          E x = ⟨x,x⟩.

If G z = z then L z = R z = F(L z), and z = E(L z). Conversely E x is fixed for every F-fixed x. Thus G also has finite count. The forward reductions

    G²ᵏ(E x) →* E(Fᵏ x),          L(E x) →* x

hold by projection and induction. In particular there is no requirement that arbitrary input terms be given as pairs.

Suppose the two properties hold for G at h with point T. Then they hold for F at 2h with point S = L T. In (3) for G take exponent 2n. Apply L to the result and put E on both inputs. Since E S = T, the two lines now give Fⁿ u. For the time calculation use the observer λz.H(L z). One round suffices to turn its application to T into H S. Property 2 for G at depth 2k with terminal value E U and the displayed forward reductions give property 2 for F with c increased by one. The observer overhead is independent of H.

[Induction](../formal/FrontierResearch/VisibleRecursion/Dilation.lean) gives the properties at every power of two and hence at every positive h by weakening the inequality. The point S may depend on h.


## 4. Moving the estimate to an arbitrary point

Fix h ≥ 1, take S as above and choose one n and M in (3). For Z in D₂ choose X in D₁ with Fⁿ X = Z. Hence

    M(X,S) = Z = M(S,X).

For any conversion Y = Z there is a constant i such that a p-round view at H Z takes at most p+i rounds at H Y. Reduce Y to a common reduct in i rounds, and use the parallel diamond on the path from Z to this reduct against the p rounds. The same i works under any H. Let a be an upper bound on the overheads of the two displayed conversions from left and right.

Suppose H Z shows v within p rounds. Use the two observers λu.H(M(X,u)) and λu.H(M(u,X)). Allow one extra round for the outer application. Provided p+a+1+c ≤ h m, property 2 shows that

    H(M(X,Fᵐ Ω))    and    H(M(Fᵐ Ω,X))

both show v. We may drop the outer application redex by stability of eventual observation. For this m take W with Fᵐ W = X. No bound on this conversion is needed.

The open term C(x,y) = H(M(Fᵐ x,Fᵐ y)) now shows v at (W,Ω) and at (Ω,W). Replacing Ω by a fresh variable in either computation preserves this closed view. A reduction in Ω repeats it, it never makes a redex with an argument, and it cannot contribute a displayed binder or variable head. Thus C(W,y) and C(x,W) already show v. [Time.both](../formal/FrontierResearch/VisibleRecursion/Time.lean) uses C004 to combine these observations. Project the two reductions back into C(x,y) and join them there. Each projection may excuse a missing piece only at a spine with its own exceptional free variable as head. Such a spine survives reduction. At a required position the two distinct exceptions cannot both apply, and neither can stand for an actual required variable. The observation therefore holds in the open term, and after all fillings.

At (U,S) this gives the observation at H(F^(m+n) U) by (3) and fixedness. Take b = h n + a + 1 + c in (1). The inequality ensures k ≥ n and gives the bound for m = k−n. This is where arbitrary delays in the choice of W and in the joining argument are allowed.

## 5. Recovering exact times at a finite depth

Here is a useful separate [rigidity lemma](../formal/FrontierResearch/VisibleRecursion/Rigidity.lean). Suppose H(Fᵏ Ω) shows v eventually. Then for each p the truth of

    H(Fᵏ U) shows v within p rounds

is independent of the closed filling U. This includes k = 0.

As in §4, the open term H(Fᵏ x) shows v eventually. From a successful p-round computation with U project back one round at a time, allowing idle rounds. Outside x-headed spines the projection follows the given reductions. On such a spine it can ignore the computation enabled by substituting U. At round p it has the desired view with possible exceptions at these spines. By confluence there is a continuation showing the exact view. But a surviving x-head could never become a required binder or closed-view variable. All exact displayed structure persists, so inducting over the view and the continuation shows that no exceptions were needed outside holes at round p. Instantiate this p-round computation with any other term.

Now let d ≥ 1 be a common multiple of the periods of X,Y. Fix costs i,j as in §4 for the conversions from Fᵈ X to X and from Y to Fᵈ Y respectively. Iterating these comparisons under powers of F costs at most i k and j k at exponent d k. This uses the same parallel diamond for composing comparisons through a common reduct.

For r ≥ 1 take h = r(i+j)+1 and let b come from (1) for Z = X. Put k = ⌊(p+b)/h⌋+1. Since d k ≥ k, we get the eventual view at H(F^(d k) Ω). Starting with p rounds on H X, use the first comparison to get p+i k rounds on H(F^(d k) X). Use rigidity to switch from X to Y at that depth at no cost. The last comparison gives q = p+(i+j)k rounds on H Y. Since h k ≤ p+b+h we get (2) with B = b+h.

## 6. Two and three rounds per layer

Use these [finite programs](../formal/FrontierResearch/VisibleRecursion/Layers.lean) with arbitrary closed arguments.

    B(t)   = λs.s t
    D      = λa d.B(d a d)          P(a)   = D a D
    E      = λa b e.B(e a b e)      Q(a,b) = E a b E

Both outputs are fixed by λt.B(t). Test n nested B layers with a hole inside. P(a) takes at most 2n rounds. Q(I,I) takes exactly 3n. The three waiting states can advance by at most one head step per round since the next application becomes a redex only after the current step. The recursive variable remains bound until the last step. Removing the exposed B leaves the same question one layer down.

For Q(b,b), a p-round witness gives 3n ≤ p+1. Apply λt.Q(t,t) to b at a cost of one extra round. The same observer on Ω shows every layer eventually, so rigidity at k = 0 allows replacement by I. Reducing the observer application preserves the bound p+1.

Consequently if H X = P(a) and H Y = Q(b,b), the minimum times on H X are at most 2n plus a constant and those on H Y at least 3n minus a constant. Equation (2) fails already at r = 3. Such X,Y are inequivalent by the conversion bound, and no F with a finite fixed set can have them both periodic. The [Lean theorem](../formal/FrontierResearch/VisibleRecursion/Layers.lean) needs no decoder from the outputs of H.

## 7. What the example tests

The rest of this section is an ordinary argument. In §6 take both arguments from the persistent generator U of [C007](../research/claims/C007.md). Write A = P(U) and C = Q(U,U). Even observers on arbitrary finite tuples from {A,C} pass the necessary conditions in C008.

Mark only the chosen input occurrences in the initial observer application. A live mark covers a whole waiting state, including any independently reduced payloads. These states are exactly

    D u D,                    (λd.B(d u d)) D,
    E u v E,   (λb e.B(e u b e)) v E,   (λe.B(e u v e)) E.

The spines under the pending binders have variable heads. Apart from changes inside u,v, the steps inside a mark advance it along its line and then expose a B around another state at the start of the line. On exposure mark just that new state. Ordinary steps outside marks may copy or erase whole marks. No waiting state can act as a binder across its boundary. Steps involving the exposed B are ordinary steps.

On any other tuple the same exterior computation is possible. Ignore internal steps until an exposure and then match it by completing one exposure in the replacement. Only holes can be displayed at live marks. Thus all views agree. If some reduct on any tuple had no live marks, every tuple could reach that same term. For a varying observer every reduct therefore retains a mark and with it a reduct of U. By confluence and C007, every representative W of the output generates every closed term. To rule out recurrence, first advance every initial payload along C007's last-argument trail past the size of W. This preserves the output class. The trail cannot shorten, and some mark still survives at every reduct. A common reduct with W therefore cannot return to W.

There is a limit to this comparison with C008. **Any operator fixing A and C directly fixes every B-fixed class.** In fact any tuple observer giving a P output on one tuple and a Q output on another acts as a projection on tuples of B-fixed classes. To see this, interpret every live mark of input i as an arbitrary B-fixed Zᵢ. Every decorated step preserves equality after interpretation, including exposure by B-fixedness. Join the P output to its specified target. This gives a chain of B layers ending at a waiting P state. The P and Q families are disjoint even with arbitrary payloads, since after removing equal numbers of B layers the waiting states are applications ending in distinct normal right arguments D and E. Unequal numbers of layers leave a binder opposite an application.

If the terminal P state itself is unmarked, all marks lie inside its payload. Indeed the surrounding B bodies and the pending body have variable heads, D is normal, and the partial application D u is no waiting state. Reinterpretation at the other tuple would still give a P output, impossible. The terminal state therefore carries a mark of some i. Interpretation yields precisely Zᵢ since the surrounding B layers act as identity. In the unary case this includes P(I), a λI-term all of whose reducts omit K. So C008 would already suffice once that extra solution was obtained. The tuple test on A,C alone misses it. This argument supplies no inverse for the arbitrary H of §6.

## 8. Remaining question

Can the required k in (1) be bounded independently of p in the finite case? The proof lets the collision, n and the conversion constants vary with h. A common finite bound would force the entire observable behaviour at Z already at one finite iterate on Ω. Even that would leave open the possibility of inequivalent programs behind permanently inactive heads. [Q001](../research/questions/Q001.md) remains open.
