# The first split can exceed any bound computed from the negative certificate

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7819307568) · [One round](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7819585475) · [Two seeds](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7819784277) · [Count](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7820030137) · [Review](../reviews/first-split.md)

Consider the finite negative walk in [Nested cuts §6](nested-cuts.md#6-an-operator-with-a-conditional-count). It detects the protected class under separation. How far would one have to extend it if there might already be a merger?

**Result on the walk.** Take any total computable bound on the installed syntax and a complete finite certificate for that walk, including the auxiliary proofs. There is a total padded list of [§5 there](nested-cuts.md#5-a-computable-test-for-the-threshold) with two unfiltered seeds and a single other nondefault instruction W. Then

* W has such a negative certificate. The first split between its two shifted displays can be later than the proposed bound. W itself has **no** display within the bound, by any route.
* In a comparison with B[W] the minimum parallel price on B[W] is **one**. We can also bound the W arm by data computed before choosing the split depth. Yet W uniquely minimizes the threshold L over all instructions.
* The seeds are actual powers of P. The other program can be padded even for the time to write out its whole certificate. Arbitrary specified finite serial delays at the seeds are allowed, subject to the order of construction below.

This refutes a local bound, including a test which tries to calculate the bound using finite equality proofs for every auxiliary input on the walk. We allow a bound total only on syntactically valid local certificates if validity does not include totality of the rest of the printer. The example **does not give negative certificates for the seeds**. They already imply P=S. In particular an induction that uses a negative certificate at every activated instruction remains possible. [TLCA 25](../research/problem.md) stays open.

**Full count of the example.** There is a closed injection of all closed β-classes into its fixed points. More generally this holds in the total schedule if the directed prices from the approved inputs to S, divided by the respective paddings, are bounded. Even a different one of two price bounds can be used on each input. See §6.

These are ordinary proofs in pure β. We use the actual normal generators f,g, single field B and terminal P = D D Q of [Nested cuts §1](nested-cuts.md#1-the-list-and-the-new-terminal). S is the other designated point. Write C(u,v) for the one-front field

    λa.H(t₀,u,H(t₁,v,G(t₁)) G(t₀)).

Here t₁ is the successor of t₀. Use its normal form in a finished field and the unreduced form during the initial front expansion. The old continuation is v. Use δ for minimum display depth to P and ρ for minimum δ on raw prints. We write a power Bⁿ for n literal nests. The price d(M,N) counts parallel rounds on M to a common reduct with N.

## 1. A shift of two stream cells

Use K for first projection, E for second, I for identity and ⟨u,v⟩ for λc.c u v with fresh c. Define

    A = λb x.⟨x,⟨B[x],b b (B²[x])⟩⟩
    Z(y) = (λx.⟨x,⟨B[x],A A (B²[x])⟩⟩) y
    z = Z(P),                 J(y) = ⟨P,y⟩.

For even l let Wₗ be l entries P,B[P],…,Bˡ⁻¹[P] followed by Z(Bˡ[P]). Thus z=W₀. There is one parallel round

    Wₗ ⇒ Wₗ₊₂.

In the last Z contract A A under the binder and the outer redex, inside first. Also J²(Wₗ) →* Wₗ₊₂ by opening P as needed, advancing the old entries and final argument by two. In particular every J²ʰ(Wₗ) is convertible to z.

Take a closed program L₀ whose weak head path, given y, returns y E … E with 2k operands. The program will compute k from its own index. The head prefix uses no step inside y. For example use a machine returning a stack of 2k marks, then pop one at a time passing the expression r E in place of the previous register r starting at y. The empty stack returns the register without evaluating it. This is a modification of the [head machine](proof-bounds.md#2-a-machine-that-keeps-the-invariant) with one extra argument, passed unchanged until popping and placed in the indicated operand at each pop.

    read(y) = L₀ y K,            Y(y) = B²⁰[read(y)]
    T(y) = R R y,               R = λr y.C(Y(y),r r (J²(y))).

Here R uses the fixed formula for C, including its literal generators. Then T(y) →² C(Y(y),T(J²(y))). In particular

    T(z) ⇒ T(W₂),             T(z) →* C(Y(z),T(W₂)).                 (1)

Neither path evaluates L₀. On halting, read(J²ʰ(Wₗ)) supplies Bᵘ[P] for u=max(2k−2h,0). Use head steps with the final K pending. After each two projections an A A can be contracted leaving exactly Z at the new argument. At the selected pair the last argument becomes its tail during the K steps, then the result is the literal entry. The entries already exposed in Wₗ have the same values.

## 2. Reading after the last identity

Use the [normal guarded code](nested-cuts.md#5-a-computable-test-for-the-threshold) Aᵧ = λi.Ŷ with every application m n in Y replaced recursively by i m̂ n̂. Under the binder i write B̂[u] for that translation of the field context with the hole filled by u, without further guarding inside u. Use the two seed instructions

| front | padding | input | raw reduct before running L₀ |
| --- | --- | --- | --- |
| 0 | 10 | B²ᵏ[P] | Y(z) |
| 1 | 11 | B²ᵏ⁻²[P] | B¹⁹[read(z)] |

Use k≥1. These inputs are fixed, by opening the innermost P. Take the ten literal layers on **every** raw print Vⱼ = B¹⁰[Mⱼ I], including the default backs which print S with the ordinary padding.

On front 0 make M₀ reduce to

    λi.B̂¹⁰[read(Zᵢ(P̂))].

Here Zᵢ uses B̂ instead of B in the two-cell stream, even in its half A. Leave all pairing, self-application and reading operations **unguarded** in this displayed intermediate term. On front 1 use the same formula with nine outer guarded fields. This syntax can be emitted before running L₀. Use the [protected forward interpreter](nested-cuts.md#5-a-computable-test-for-the-threshold) in the closed normal controller at a free numeral. To add a serial delay as in [Bounded reading](bounded-reading.md#3-a-price-which-survives-a-different-order), first emit the delay applied to this intermediate expression. The delays can be any given constants, for instance 100 and 121.

There are two useful reduction orders.

1. Run read under the binder. At 0 this gives λi.B̂¹⁰⁺²ᵏ[P̂], the exact normal code for the instruction. At 1 the resulting exponent is 9+2k = 11+(2k−2). With a delay one can do this before contracting any delay step.
2. Instead fire the outer application to I before running read. Clear just the identity guards, including under the binders of the stream. This gives exactly the last column after inserting the ten literal layers. No calculation of k has occurred.

Before we know that k exists, we already have

    V₀ =β B[V₁] =β S.                                                  (2)

The first equality follows from the common spelling Y(z) in the second order. The second uses the front/back link at 1 and the default back. The link is an identity of fields independent of fixedness of the two payloads. Hence also Y(J²ʰ(Wₗ)) =β S by §1 with all proofs available before computing k.

The proof of the depth inequalities in [Nested cuts §5](nested-cuts.md#5-a-computable-test-for-the-threshold) needs only the first reduction order and the supplied fixedness. In particular there is no requirement that every path build the normal code before firing the outer application.

## 3. Paying one round for the whole shift

Take a finite open path of parallel rounds on one hole, using Hᵢ for whole contexts.

    H₀ = B ⇒ H₁ ⇒ … ⇒ Hₜ = C(Y(z),−).                                 (3)

Start with the six single front steps, the first contracting f f, then finish the numerical data and perform the second order in §2 on the new front. Leave the hole entirely alone. Take t≥4. Parentheses in the definition of W below nest the contexts from left to right.

    W = H₁[…Hₜ₋₁[T(z)]…],           U = H₂[…Hₜ[T(W₂)]…].

These are finite closed terms. We have

    W ⇒ U,                 B[W] ⇒ H₁[U] ←* W.                          (4)

For the first arrow advance all the contexts by one round and use the first part of (1). For the second do the same starting with H₀. Use parallel substitution to include nested contractions. For the last arrow keep the surrounding contexts intact and use the second part of (1). This proves fixedness of W. The [stdin test](../experiments/first-split/trace.py) checks the one-round comparison given (1) and (3), for arbitrary such contexts. If W reduced literally to B[W], its outer H₁ would return to a six-operand stop after at least one complete front block. Its tail would have an existing child application whose operator has no abstraction reduct. This cannot reach the literal G with its immediate operator admitting an abstraction. Thus d(B[W],W)=1.

The finished comparison for the walk is separate. Complete H₁ in (4) just to the one front with V₀ still raw, giving W →* C(V₀,U). Supply (2) for that auxiliary. For the additional comparison

    U →* Z′ ←* B²[U]                                                   (5)

retain the H₂,…,Hₜ prefix of U on the left. Inside it take T(W₂) to

    C(Y(W₂), C(Y(W₄), T(W₆))).

Use two steps of the stream comparison, by taking the second path of (1) at W₂ then at W₄. On the right advance the first t−1 contexts H₀,H₀,H₂,…,Hₜ₋₂ to H₂,H₃,…,Hₜ respectively. Take each of the remaining two contexts to Hₜ, advance their z arguments to W₂ and W₄, and advance the final T(W₂) to T(W₆) in the register. Thus all comparisons are literal reductions involving no execution of L₀.

## 4. The entire local certificate before the depth is chosen

Calculate the integer M of [Nested cuts §6](nested-cuts.md#6-an-operator-with-a-conditional-count) from the left arm of (5). That is a bounded syntax computation. In particular, enumerating all reducts of U within the prescribed finite number of individual steps never needs to run a machine to completion. It can include steps of the deferred computation.

Take the specified walk through M on U as follows.

* Advance the Hᵢ contexts to Hₜ. Select their old continuations. They are convertible to W by (4), the corresponding open equalities Hᵢ =β B and fixedness. For the auxiliary use (2). These contexts have an outer field binder already and cannot give P at the root.
* From T(W₂) and then T(J²ʰ(W₂)) expose the two head steps and take the old child. Each continuation equals T(z) and thus W since W =β Bᵗ⁻¹[T(z)] and T(z) is fixed by (1) and (3). For each auxiliary use (2) and the stream equalities. No head stop can give literal P. The only two-operand stop before the field binder has as final argument a stream with a pair reduct. It cannot give the normal Q since its open body reaches its bound head with two arguments, whereas Q demands more initial binders.

These are genuine early choices. For Hᵢ still partway through a front, finish its head steps to the six-argument stop. For a context past that stop the hole has stayed untouched in the child. In either case the child at the tail split has its literal wrapper on the continuation. Address normalizations do not enter it. At T take the field binder and the same stops. The negative root traces use finite mismatches alone. This proves existence of the required finite certificate, even including the equality proofs on **every** auxiliary in those presentations.

Here is the effective order, to avoid any appeal to a self-confirming acceptance.

* With an integer parameter e for the calculation of k, form the finite program L₀ calling e. Install the generators, W and all comparisons above effectively. Use [program index self-reference](certified-histories.md#1-install-a-reader-at-each-address) for the printers. Given e the ordinary program for the printers is produced without running e. The seed branches generate the intermediate syntax from §2. To compute it from installed syntax they only need the formulas for B, P and L₀. The branch at 2 generates W from (3). When computing that path use the actual seed branch at 0, which never requests the branch at 2. No branch requires inlining a whole term in itself.
* Write out the certificate above. The test for address 2 accepts it and sets N₂=M+12 or any effective larger padding calculated at this point. One may include the external time to propose the certificate and the reverse proof price here. The remaining addresses are defaults. Compute the proposed bound g from the syntax and this certificate.
* Let e perform these same finite computations at its own index, using the program recursion theorem, and return any

      k > max(g, M, N₂+t+11).

  One can further exceed any fixed computable function of all the data obtained so far. For the halting argument the finite certificate is valid with L₀ treated as deferred. Even the equality proofs for the auxiliary slots are available then. This is why a second unfiltered seed was used. A hypothesis that g halts only on semantically total installations would not justify this step.
* Now the seeds really are the stated successful instructions. The programs satisfy the total version of the threshold theorem. There is no assertion that the seed padding includes the time to calculate k, write the two large inputs or verify their fixedness. The inputs are specified by effective formulas and their proofs can be produced after k is known.

Thus this is an instance of the **total** schedule, with the indicated serial delays if desired. In particular the exclusions from the two input calculations are explicit. The unfiltered seeds do not implement the authorization convention of [Bounded reading §1](bounded-reading.md#1-programs-that-can-wait) with an external time charge for writing out every approved input.

## 5. Depths and the actual first split

At a literal B layer any departure other than the old input gives depth at least 1+ρ. The same lower bound on a departure applies to Hᵢ by prepending the path from B with its hole untouched. In any finished continuation from the prescribed one-front C the old child and front are retained, and a new choice comes from a raw print. This is the [field reading](nested-cuts.md#1-the-list-and-the-new-terminal) and it works also when calculations took place in the payloads before the field was exposed.

In §1 the reader has no earlier head stop reaching P. By [exact weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) until selecting the entry the last operand is K or a tail with a pair reduct. Neither can give Q. Thus when reading Bᵘ[P] the minimum is bounded below by min(u,1+ρ). For u>0 a positive display must reach a binder, so can take the intervening head steps first. For u=0 the lower bound is automatic. This also proves the needed lower bound for arbitrary reductions of those reader expressions. The T stops were checked in §4. Therefore for T(z) or T(W₂), if the route takes h old continuations then the indicated front, the cost without a fresh departure is

    h+21+max(2k−2h,0).

The minimum is k+21 and requires h=k. It is attained by the literal steps above. For W and U put d=t+k+20. With their t−1 outer layers we have

    min(d,1+ρ) ≤ δ(W), δ(U) ≤ d.

For the upper bounds expose the Hₜ contexts and use the specified continuations. For the lower bounds one can prepend the open reductions from t−1 literal fields to the Hᵢ contexts. In particular these layers cannot be bypassed by a different choice of evaluation order.

The total calculation gives L+5≤ρ≤L+10 and δ(S)=1+ρ. The seed instructions contribute 10+min(2k,1+ρ) and 11+min(2k−2,1+ρ) to the minimum L. Indeed in a literal power a first fresh departure is available at the outer layer, giving exactly 1+ρ if cheaper. We took k>1. All contributions using 1+ρ exceed L, which is finite by the seeds. Hence

    L = min(2k+9, N₂+d) = N₂+d

by the strict choice of k. In particular δ(W)=δ(U)=d, W alone minimizes, and no test of depth g finds the display. The seed depths need not remain their exponents after the new instruction is installed.

**Where the paths separate.** Choose the exhibited minimum display of U and append it to both W →* U and W →* C(V₀,U), using the second position in C on the latter arm. Through t−1+k fields the two routes take the old continuation. At field t+k the shorter chooses the front and the longer chooses the continuation.

The two occurrences can indeed be retained in an additive labelled completion, as required to test the [interval argument](gate-intervals.md#1-noncrossing-without-a-normal-form). To see this, finish the H contexts and expose at least k+2 successive C fields from T on both paths before running the reader. The first t−1 contexts on both arms are the same completed Hₜ from (3), allowing the first V₀ to advance on the longer arm. The shorter arm starts its T calculation with the advance of z to W₂. The longer takes one T opening and the advance of J²(z) to W₂ in the continuation. Both paths, up to residual work, factor through the same k+2 openings from T(z). Move any preliminary register work after the head contractions by substitution, reproducing it separately in copied operands. In particular the first front from T on the short arm gets the advance of z, while on the long arm it can stay as Y(z). The same exchange applies to an already read front and later openings in the separate continuation. These are ordinary parallel residual squares, valid for the additive labels with the same initial weights. Complete the resulting work inside the separate slots by labelled confluence. Every pre-existing wrapper under its permanent field name survives. Thus at the claimed field the two choices are in **different** slots of this common presentation. No identification of the terminal occurrences follows from a bound on the number of initial paths in U.


## 6. Counting the solutions, including divergent terms

Take **any** total schedule as in Nested cuts §5. Thus all inputs x are fixed, at each address a raw print B¹⁰[M I] has M reducing to the normal code of Bᴺ[x], N≥10, and the links with the defaults give x =β S. There is no bound on the running times, number of distinct instructions, or the prices of comparisons in the reverse direction.

**Sufficient condition for a closed injection.** Suppose for an integer n≥4 every input, including defaults, satisfies at least one of

    d(x,S) ≤ n(N+5),                  d(x,Bᴺ⁺⁶[x]) ≤ n(N+5).               (6)

Then the count is ℵ₀. In particular this applies to **finitely many literal inputs**, using just the first bound. It gives the full count for §§1–5 even though the merged class can be reached by a trial with reverse price one.

### A delayed terminal

Write Iⁿ in an application for n separate arguments I. Reuse only the field notation from before, with fresh variables in these new definitions.

    G₀ = λp q a.p p q a t₀ (a x) (q p q a t₀)       with x free
    Q′ = λi x.i G₀ f g
    D′ = λu₁…uₙ r q t.q I (r Iⁿ r q t)
    Δ = D′ Iⁿ D′
    X(v) = Δ Q′ v.

Both D′ and Q′ are closed normal. The first n head contractions are the dummy steps. The next contracts the r binder. Its result in the prefix is λq t.q I (Δ q t). Supplying Q′ and v yields Q′ I X(v). The remaining head steps give exactly B[X(v)] at the first binder. Thus v ↦ X(v) is a closed family of fixed points, with no condition on the closed v.

Fix v for now. Use δ′ for the minimum display depth ending at any literal X(v′) with v →* v′. Use ρ′ for the raw minimum for these displays. Two costs suffice.

**Transport through r parallel rounds.** A display after moving the starting term forward r rounds costs at most ⌈r/n⌉ additional choices. For up to n rounds, project that path over the given display using the rectangle. In the terminal all those rounds can do is advance the tag and take some of the n dummy steps. The only available steps outside the tag before the last of these rounds are the consecutive dummy contractions, with the next redex new each time. Complete one opening to a field with a terminal of the same kind. The [stdin test](../experiments/first-split/trace.py) verifies the prefix up to Q′ I X(v′) for arbitrary normal Q′ and arbitrary reducts of the tag, through n rounds. Finish the exterior separately retaining the selected wrappers. As in the [normalization proof](nested-cuts.md#3-the-terminal-in-a-normalization) the terminal sits at the root or within a permanent wrapper. In each surviving copy only the internal rounds count. Iterate in blocks, padding a last partial block by idle rounds.

**Transport through simultaneous normalization.** Normalizing any disjoint family of normalizable pieces costs at most **four** additional choices in all. Use [Normal inputs §1](normal-inputs.md#1-a-projection-for-any-literal-target) with inert boxes on the operators outside the pieces. The only new check is what an internally normalizing boxing of X(v′) can do to its marked Δ. Follow this entire closed prefix through its n dummy applications and supply of D′. At supply immediately mark the new prefix under the two binders. Before each supply the prefix is closed, and the original D′ halves cannot reduce internally. A blockage by a box on the operator at a dummy step is as decisive as one at the final supply.

Number generations from 0. A new prefix inherits the application spine and its boxes from the active half's body. Its two D′ halves come from the operand half, with possible additional outer boxes from the two r sites. Boxes around a whole prefix do not affect its internal applications. Starting with generation 2 all spines inside the prefix come from the original right body, as do the decorations on the new r sites. An operand root box is carried to the next operator and the next operand. A box on the operator r in that body stops generation 2, one on the operand r stops generation 3 at latest. All other checks, including under the unused binders and on the spine applications, repeat from generation 2. Hence either every generation can fire or the first blocked generation is j≤3.

In the unblocked case an internal normal form would lose every mark. This is impossible. Erase boxes and truncate the succession after a generation number larger than any used in this finite reduction, by a free variable at that number. At each earlier generation use the one-step supply result with the replacement already made inside. Use the same replacement for every intermediate dummy phase there. The marked steps now replay as equalities and ordinary steps by substitution, since each replacement is closed apart from the fresh variable. But at the root this expression applied to Q′ and v′ reaches that many fields ending with the variable applied to Q′ and v′. The old wrappers preserve the variable, contradicting confluence with a variable-free result.

In the blocked case each surviving mark in an internal normal form is at generation j, possibly partway through the dummy steps. Use the same truncation at j+1. After erasure, complete any surviving j prefix by its remaining dummy steps and one supply to realize the indicated replacement with Δ restored at j+1. To justify the terminal there, first join the truncated reduction with the j+1 fields ending at the free variable applied to Q′ and v′. Complete those fields retaining the old path. In the final payload the free head stays, Q′ is normal and the tag can only reduce. Restore Δ. This proves the bound without requiring normalization of the tag. Applied inside any selected route, this argument only uses the closed terminal, whose internal normal form can be taken before the exterior is finished.

### The estimate

The initial arity of X(v′) is n+3, larger than any stop of S before its first binder. S thus cannot reach that root, and δ′(S)=1+ρ′ by reading the first choices. Indeed the old choice just returns S and all raw choices can be made. Suppose ρ′ finite. At a minimizing raw print the first ten choices are forced old, since a new print would require at least 1+ρ′ in total. Normalize M alone in M I, using the four-choice estimate. Advance the two decoding rounds, costing at most one more choice. This gives

    δ′(Bᴺ[x]) ≤ ρ′−5,                  δ′(x) ≤ ρ′−5−N.                  (7)

All N old choices are forced by the same fresh-print argument. If the first bound in (6) holds, move the display at x to the join and prepend the other arm. This gives δ′(S)≤ρ′, impossible. If the second holds it gives

    δ′(Bᴺ⁺⁶[x]) ≤ δ′(x)+N+5 ≤ ρ′.

So once again all N+6 choices must be old. They require at least δ′(x)+N+6, also impossible. This proves ρ′=∞.

### Distinctness

Every reduct of X(v) has a display to some X(v′) with v →* v′. Use the first transport bound, starting at depth zero. Thus any term convertible to X(v) has such a display by confluence. If that term is X(w), a shortest display of positive depth must first reach the field B[X(w)] by exact head factorization. The old choice contradicts minimality and a new one contradicts ρ′=∞. Hence X(w) →* X(v′). On the head route to the first binder only the initial stop has n+3 operands. During the dummy steps the arity falls, and after supplying the tag the arities are at most three. At the initial stop the last operand reduces independently. It follows that w →* v′ and so w =β v. This proves the claimed injection. Countability of finite syntax gives the matching upper bound.

## 7. Resumption

The full negative schedule, which requires a walk for **each** nondefault input, is a different operator. The thresholds at the two seeds can be strictly greater than the one at W even though the certificate for W uses only earlier data. A computable bound extracted locally from the minimizing certificate cannot just replace agreement through the marked terminal.

In the total version a finite count would require for every n a single approved x violating **both** bounds in (6). More precisely, if X(v)=S, choose a minimizing raw print for this tag, which exists by display transport. Its input violates both. The next question is whether one can force a contradiction by using the negative certificates of *all* sources of a split, including the possibility of returning to the same source. A high forward cost at some inputs is compatible with their having a finite negative certificate. The original spectrum remains open.
