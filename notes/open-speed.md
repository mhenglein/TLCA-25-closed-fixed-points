# Which fixed points can emit a layer in one head step?

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7732658501) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733045818) · [Curry](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733132963) · [Closed inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733203169) · [Arity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733278707) · [Review](../reviews/open-speed.md)

A fast enough family of ordinary fixed point combinators would force a zero-rate fixed point whenever the set of fixed classes is finite. Can one save rounds by emitting several layers at once? We settle the case of at most one head contraction per layer, allowing arbitrarily many layers to cost **zero**. We also classify this case for arbitrary closed solutions at an operator without an abstraction reduct. The answers differ.

* At a free variable f the only possible fixed class in this regime is Curry's. Every other open fixed point has arbitrarily long runs with at least two head contractions of arbitrarily high prescribed rank in **each** layer.
* At any closed Z without an abstraction reduct the regime consists precisely of the classes

      P P     where P = λx.R(x)(x x) and R(P) =β Z.                       (1)

  Two such classes agree exactly when the guards R(x) agree at a **free** x. For every positive arity k the guards with head x and k arguments already yield a closed injection of all closed β-classes. At Z = Ω there is a computable invariant on the entire regime separating all those arities and the Curry choice.

These are ordinary proofs. In particular a head step is different from a parallel round. We give the exact asymptotic parallel cost in this regime. The general acceleration test and the [unrestricted count](../research/problem.md) remain open.

## 1. Observation and cost

Use finite λβ. Let Z be either f or a closed **zero**, a term without an abstraction reduct. Work respectively with terms open at most in f or closed terms. Suppose X =β Z X. A head step has the form

    (λx.M) U₁ … Uⱼ → M[U₁/x] U₂ … Uⱼ,       j ≥ 1.

For f take deterministic weak head steps until f B, emit one layer and continue in B. For a closed zero stop instead at the first application A B where A has no abstraction reduct. Emit a layer and continue in B. A segment consists of its steps before emitting a layer. The second stop rule is semantic. No decision algorithm for zeros is assumed.

Every segment terminates, with A =β Z and B =β X. Indeed a common reduct with Z X is an application of a zero to a reduct of X. For f use ordinary head factorization. For closed Z, while the left child has an abstraction reduct, any reduction to such a display must contract the root eventually. Use [exact head factorization](../formal/FrontierResearch/WeakHead.lean) to reach that same endpoint by a head prefix and a suffix without root steps. The final operator of the prefix must therefore be a zero by confluence. An earlier stop also persists under every reduction, with the children reducing separately. This proves the assertions, including when the starting term already displays.

The regime of the theorem means there is a β-equivalent representative whose sufficiently late segments each have at most one step. Finite initial segments are unrestricted. We do not prescribe which segments use zero steps.

Write d(U,V) for the minimum number of parallel β-rounds from U to a common reduct with V, allowing an arbitrary path from V. Use the [rate](binary-spellings.md#1-rate-on-a-periodic-class) ρ_Z(X) = lim d(X,Zⁿ X)/n, invariant under β. If the infimum of ρ_f(X) over **open** X =β f X is zero, each closed F with finite fixed count has a fixed class of rate zero. Substitute F in both paths of every comparison. This cannot increase the cost. The resulting fixed classes have rates with infimum zero, hence minimum zero by finiteness. The [one-step recursion on fᵐ](positive-rate.md#1-rate-and-return-time) for m > 1 only guarantees a return at m.

## 2. Transporting a supply of an argument

We use the rank and projection method of [Xuyang Peng, Double Fixed Points and Uniform Universal Generators, §3](https://hexagonmath.org/pdf/2612.01327v1#page=5). We give the extra tracking rule and its justification, including for the semantic stop. No result on double fixed points is needed.

Start with rank zero on every node. At a contraction of rank r, the label of the contracted abstraction, take the maximum with r+1 on the root of the inserted argument at each replaced variable, also taking the maximum with that variable's label. On the root of the result take the maximum with r+1 and the old application label. Keep all other labels. These are the [dates of A015](../research/approaches/A015.md#dates-on-syntax-nodes). The rank of a head event is the label of its abstraction, and its record consists of the abstraction and the j arguments.

Mark one event e in the head computation. Give a fresh token to the inserted argument roots and the result root of e. At all contractions carry tokens by union through the same variable and application root operations. **Do not** pass tokens on the consumed abstraction to new roots. Write e →ₛ h if the token is on the abstraction consumed at a later event h. Then r(h) ≥ r(e)+1. Tokens are bookkeeping for this particular run. Multiple marks are equivalent to repeating the test with one token at a time.

**Projection.** Under finite reduction every target event comes from a source event in the same layer, in order, with each component of the record reduced. Reading labels inherited from the source, corresponding ranks coincide. All source events above a fixed finite rank threshold survive. For two matched events a supply edge holds on one side exactly when it holds on the other.

Here are details. Use a simultaneous step selecting only redexes of rank below N. As in Peng's proof, a head contraction selected in that step is skipped. Otherwise the same head contraction is present on the target with reduced components. After doing the matched contractions the remaining terms are again related by a simultaneous step with the same bound. This follows by simultaneous substitution. At a variable take the union of the token sets and the maximum of the ranks on the roots. Both operations commute with raising a root by a common label, and hence with substitution composition. At a matched marked step put the same fresh token on both sides. No step of the simultaneous comparison is marked. At a later matched event the two participating abstractions have the same root token set, even if intervening events were skipped.

A source display persists, permitting descent to the arguments with the same relation. For the semantic stop, an unskipped step leaves the outer application intact in the comparison. Its left children are related by reduction, so they agree on existence of an abstraction reduct. Thus the target cannot stop before an unskipped event. For the ordinary observation use preservation of a variable head. There are finitely many steps to each source display. This proves projection for one round, and composition proves it for a finite path. The threshold may exceed all contracted ranks in that path. In particular h rounds from all-zero labels contract only ranks below h, by induction on rounds.

**Shift.** There is a constant c ≥ 1 such that the events of rank ≥ c in layer i have distinct order-preserving matches in layer i+1, with componentwise β-equal records, ranks lowered by at most c and all supply edges between such events preserved. Use the finite join of Z X and X, starting with the trace of X inside Z X, one layer later. Transfer through the join by projection, lifting all events back on the other path. The two inherited rankings of the common term differ pointwise by a bounded amount. The same bound persists during each subsequent identical observation by the maximum and successor rules. Increase c to cover this difference and the survival threshold on the first path. Use the same correspondence for every mark, since the marks do not affect the reductions.

**Large ranks.** The ranks of the events are unbounded. After d complete parallel developments from zero labels every remaining redex has rank d, and in any continuation all redexes have rank ≥ d. Each complete development contracts all original redexes inside first. Residuals keep their abstraction labels and new redexes receive a strictly larger rank than their creator by the three creation cases, as in [A133 §2](bare-seed.md#2-why-the-labels-force-both-halves). All labels after d rounds are at most d. A trace from the developed finite term still needs infinitely many events since each output without an event removes a proper subterm. Project back. This also shows that the trace after d developments consists precisely of the events of rank ≥ d in the original trace, preserving their layers and measuring rank before resetting labels.

## 3. A forced edge in the one-step regime

Start with the specified representative. Drop the finitely many exceptional layers and reset all labels to zero. The new start is still in the same fixed class by cancellation. Each segment now has zero or one event.

In this regime a positive rank on a consumed binder can only come from substituting a whole binder as an argument at an earlier event. More precisely an event of rank r > 0 has a supplier of rank r−1. To see this, head computation does not reduce under binders. An occurrence bound by a lambda still has its original zero label until that lambda fires. Arguments in head steps have no free names except possibly f, so they cannot insert new occurrences captured by this binder. A result root of a head step can never be a binder, since the step must finish the display. With extra pending arguments a binder there would require another step. Thus a positive label on a binder is a maximum of contributions from whole insertions. The same reasoning for a token shows that when an event p supplies a later binder, its **interior** was already present at p. Once inserted, the abstraction is closed except possibly for f. Its interior may be copied but is untouched until consumption.

Choose e of rank at least c+1 supplying a later event h, and p of rank r(e)−1 supplying e. Such a chain exists by unbounded ranks, tracing back twice. Shift the chain by one layer. Write p′,e′,h′ for the images. We have

    p →ₛ e →ₛ h,                 p′ →ₛ e′ →ₛ h′.

The event p′ is strictly later than p and no later than e, since there is at most one event per layer. The event e′ is in the very next layer after e.

Both e and e′ have exactly one argument. In the semantic rule the step must be a root step. In the ordinary rule an extra pending argument would have to be the untouched payload of the displayed f. No token of that step would enter any future event. Also e cannot simply hand the whole next payload to its argument. Then only the root of that payload and the discarded part of the display could bear its token. A token on the root of the next application cannot reach a consumed abstraction here, since every contraction finishes its layer.

Consider the binder at e′, the operator in its one-argument application. It cannot be a literal binder already inside the abstraction of e. Such a binder would predate p′, yet this one bears the token of p′. As no reduction intervenes, the remaining possibility is that e inserts its argument as the entire binder in operator position. This proves

    e →ₛ e′,                 r(e′) ≥ r(e)+1.

Shift this edge. The image of e is the same e′ by uniqueness in its layer. The new edge raises the rank again, so we can shift indefinitely. Hence from e on there is one event in **every** layer, with consecutive supply edges and componentwise convertible records.

This proof needs the supplied occurrence and the order of its creation. Equal records alone do not force successive payment. For example with A = λx.f x and X =β f X, the events in A(A X) have equal records modulo β and can both disappear in one parallel round.

## 4. Reading the finite binders

For every late i the literal state is Pᵢ Pᵢ₊₁ with

    Pᵢ = λx.Rᵢ(x) (x Bᵢ),                 Bᵢ[Pᵢ₊₁/x] = Pᵢ₊₂.               (2)

Here the second equality is literal up to names. Indeed e inserts its whole argument as the next operator. The next payload is an application with that operator and one argument. In the ordinary rule Rᵢ is literally f, since the substituted argument is a lambda. In the semantic rule Rᵢ(Pᵢ₊₁) =β Z, so Rᵢ(x) cannot have an abstraction reduct openly.

Follow the right branch indicated in (2). Each Pᵢ has a finite positive depth dᵢ of nested terms λx.R(x) (x □) ending in a bound variable. This is a statement about syntax. To prove it, descend the finite original term with a substitution of some later P terms for previously opened variables. If a subtree becomes a later P under that substitution, it is either a variable or already has the displayed shape. Indeed substituted lambdas cannot supply an application node or the fresh bound head x. At its remaining hole extend the substitution by the next P according to (2), obtaining another later P. Descent must stop at a variable in the substitution domain.

Every left operator along this branch has no abstraction reduct when opened. Its realized substitution, including that for the current binder, gives a zero or f, which would be impossible if the open operator could become a binder. Therefore all reducts preserve the branch and its depth. Adjacent records agree modulo β, so all dᵢ equal some d. In forming Pᵢ₊₂ from Bᵢ, if the terminal variable is the outermost x then its new depth is (d−1)+d. Otherwise it is d−1. Equality to d forces the former and d = 1. Thus Bᵢ = x.

In the free case we have exactly Δ = λx.f(x x) at every late binder, so X =β Δ Δ. In the closed case take P equal to any late Pᵢ. Since Pᵢ =β Pᵢ₊₁, equation (1) follows.

**Converse and injectivity.** In (1), P P reduces in one step to R(P) (P P). The operator is a zero and the next state is identical. For the free case use f for R. If two such presentations agree, take a common reduct. On each side it consists of zero or more displays followed by an application of two reducts of its P. Indeed a contraction of this pending root, even after reducing both halves, yields a reduct of the displayed unfolding by substitution. Exposed operators persist as zeros. The two sides must have the same number of displays, since a pending operator is a lambda. At the pending pair the halves therefore agree modulo β. Open their binders and compare left children, which cannot become binders. This gives precisely open agreement of R and the other guard. Sufficiency is congruence.

**Rate.** Every presentation has rate one. For the lower bound after e the ranks grow at least by one per layer. A common reduct with Zⁿ X has n initial displays without events. Thus the charged path must skip the first n layers' events. The rank bound in §2 gives d(X,Zⁿ X) ≥ n−O(1). For the upper bound one contraction gives R(P) (P P), then unroll again at the inner call. A fixed join of R(P) and Z works simultaneously at all n levels. In the closed case this overhead need not be zero.

**Alternative for all other fixed points.** For every positive length l and rank threshold b, arbitrarily late runs of l consecutive layers each contain at least two events of rank ≥ b. Fix any d. If all sufficiently late layers had at most one event of rank ≥ d, taking d complete developments would put us in the regime just classified. So there are arbitrarily late layers with two events of rank ≥ b+lc. Apply the shift l−1 times. Conversely a member of the regime cannot have this property in any representative. Transfer high events to the one-step representative through a finite join as in §2.

### A pointwise equation suffices

For the ordinary observation the conclusion that X is Curry or has the stated long runs holds even if we assume only

    X(f) exposes arbitrarily many unary f layers,
    X(Ω) =β Ω X(Ω),                 Ω = (λy.y y)(λy.y y).                  (3)

In particular it holds for all programs X(f) = Y f giving a fixed point at every **closed** input. The two tests of [A108 §2](closed-choices.md#2-why-the-tests-can-be-repeated) give the first condition. The first condition and cancellation at Ω preserve the second condition on passing to any tail.

Only the shift proof needs adjustment. Lift the two reductions to a common reduct of X(Ω) and Ω X(Ω) to the open terms X(f) and f X(f). This works because Ω has only itself as reduct and cannot supply a binder. The resulting two open endpoints agree literally after substituting Ω. Their ordinary observations match exactly in layers, with records identical **after** substitution. Indeed any reduction to a displayed f B in either observation replays under substitution until reaching Ω B′. No earlier state can already be a literal Ω applied to a single argument. Its operator before substitution would have to be f or the literal Ω, since neither immediate child of Ω contains Ω. The latter contradicts productivity. Thus both observations stop at exactly the same places in their identical filled computation. The same argument works through every succeeding layer.

For the rankings on the two lifted endpoints fill each f by Ω, giving its root the label on f and the new interior nodes zero. This commutes with every replayed head contraction and token operation, since the inserted Ω never fires. Compare the resulting two finite labellings as in §2. We obtain the same shift with componentwise convertibility after specializing to Ω. This suffices for §3. In §4 the left operators of the open expressions (2) are literally f. After specialization the right branches still have persistent application nodes since Ω is a zero. Thus depth is still invariant and forces d = 1. The late open halves are both Δ. Reinstating any removed prefix gives a term β-equal to Δ Δ, since f(Δ Δ) =β Δ Δ.

This is a statement about the open observations of the program. No open fixed equation was inferred from the pointwise equation before classifying the one-step case.

## 5. A computable invariant on the promised inputs

First let Z be any closed zero. For k ≥ 1 and a closed label t take

    A = λa b c w₁ … w₂ₖ₋₁.Z,      Tₜ = λs.s A t,
    Rₜ(x) = x Tₜ Iᵏ⁻¹,             Pₜ = λx.Rₜ(x)(x x),

where Iᵏ⁻¹ denotes that many successive identity arguments. Then

    Tₜ Tₜ →* A A t t →* λw₁ … w₂ₖ₋₁.Z,
    Rₜ(Pₜ) →* Tₜ Tₜ Iᵏ⁻¹ (Tₜ Tₜ) Iᵏ⁻¹ →* Z.

Thus (1) holds. The open head x recovers k and Tₜ by confluence and then t by opening the binder of Tₜ. This proves the claimed closed injections and disjointness across arities, including arbitrary nonnormal labels.

Now take δ = λy.y y and Ω = δ δ. We need an auxiliary fact.

**Lemma.** If R(x) has at most x free and R(P) =β Ω for a closed P, then either R(x) =β Ω openly or R(x) reaches head x.

Indeed R(P) reduces to Ω, whose only reduct is itself. Pull back the first head event of Ω through the finite reduction, by ordinary projection of a divergent head computation as in [Peng, Lemma 3.2](https://hexagonmath.org/pdf/2612.01327v1#page=5). This uses no rank bound. The corresponding head state has width one with both components reducing to δ. If R(x) has not already reached head x, these steps up to the event replay openly. We get a state U(x) V(x) with U(P),V(P) both reducing to δ. If specialization supplied the active binder in place of x, head x has already been reached.

For either component D(x), ordinary head factorization gives the following alternatives. D reaches head x, reaches λy with body headed by x, reaches λy.y W with W headed by x, or reduces openly to δ. To see this, follow the specialized normalization at the successive positions of λy.y y. At each one the open calculation either asks for x as head or displays the required constructor and arity, since a different local variable head could never change under specialization.

If U reaches head x or does so under its binder, applying to V gives head x. In the third case the result is V (W[V/y]), with the argument headed by x. By the same four alternatives for V, this reaches head x too. If U reduces to δ, continue at V V. An obstruction in V now gives head x by the preceding cases. Otherwise we reach Ω openly. This proves the lemma.

Apply the lemma to the guard of (1). An open head x must have positive arity, since P is an abstraction. The two outcomes are disjoint by confluence. Given any representative in the regime, search through guard syntax and finite proofs of (1) and of equality to the input. Then search in parallel for open equality of R with Ω and for a head x. Return 0 in the former case and the arity in the latter. The open guard comparison in §4 proves β-invariance on this promise. The zero answer singles out the Curry class, taking R(x) = Ω. Each positive answer contains the entire corresponding injection above, so no computable β-invariant classifier total there can separate two labels **within that injection**, by [precompleteness](marked-answers.md#2-what-a-classifier-can-see).

## 6. Limit

Even a term with many head events per layer can have parallel rate one. In Turing's choice take U = λx y.y(x x y). For U U f the two steps expose f and restore the call. The next U U is created on the first step, so its expansion can overlap the second. In k rounds expand k nested U U, leaving all applications to the y binders pending. One round supplies all the f arguments. The ranks of the first steps grow by one each layer, giving the matching lower bound by projection. Thus counting head steps alone cannot settle the rate.

Likewise no late-event test above decides its own promise. Formula (1) gives a positive search for membership. We have no semidecision for its complement among all fixed inputs. The new invariant at Ω need not halt outside (1). Nor is an arbitrary pointwise choice an open solution at f. The two [divergent tests](closed-choices.md#1-which-programs-agree) alone give productivity.

The obstruction to a general lower bound is simultaneous work in several calls. The proof in §3 used the absence of intervening head events when it placed the next supplied binder. Further activations in that same layer can install a new binder under a surrounding call. Can arbitrarily long stretches of two or more high events per layer sustain a rate below one at an **open fixed point**? A general answer would test this route to [finite exhaustion](positive-rate.md#4-consequence-for-finite-count). The original problem remains open.
