# A closed cyclic return and the cost of all positive powers

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7811176031) · [Cycle](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7811371014) · [Excess](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7811589845) · [Powers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7811624639) · [Review](../reviews/limit-register.md)

There is a single closed return which defeats **every ordinal rank** in the [replacement test](free-substitutions.md#4-prices-with-unbounded-finite-replacements). We add one unconditional link to the two-list program to get the initial equation. The unrestricted version still has one or two fixed classes, including all nonnormal solutions. Even after all well-founded substitutions, any restriction to a common linear growth bound on the other trials forces infinitely many fixed classes. The actual repetitions of the one added link are enough to see the failure of a rank argument.

There is also a test **without imposing a growth bound**. If there is no closed injection into the fixed classes, some literal G fronts v are fixed, with their key G[v] at cost zero from the default B, yet

    d(Fʳ[v],v) ≥ L                    for every r ≥ 1

at arbitrarily large L. Here d charges just the first path to a common reduct. Section 4 gives the price against **any** starting term, including a stronger inequality at the actual released trial. The conclusion about positive powers applies also to the previous program with no new link. Each such v is in the **same** class S, and for a fixed v these costs are bounded independently of r. These are ordinary results in finite pure λβ. [TLCA 25](../research/problem.md) is open.

## 1. Two programs and their common rules

Use the [notation and hypotheses of Free substitutions §§1–4](free-substitutions.md#1-measuring-at-the-first-pair). Square brackets mean literal insertion, = means β-equivalence, and →* means forward reduction. Put

    Ω = (λv.v v)(λv.v v),        ⟨l,r⟩ = λs.s l r,
    B = G[Ω],                    F[x] = ⟨G[x],J_B[x]⟩.

G and J are installed lists with an old input under a rigid wrapper. Each front expansion prints in front and moves the old payload to a new first child. A back expansion adds a last child. In J each stage and terminal carries its thread, writing it bare in the first field of every new pair. The thread is initially B. In G each back releases Ω. The raw front v at address k has k+1 forced successive I I steps with last operand K before release, for I = λu.u and K = λu w.u. Write x for the literal decoded term.

Keep the special front ⟨B,J_B[S]⟩ and the ordinary negative trials x with their initial thread bound. Take S reducing to this very special pair by a fixed self-application. J links all the solutions of y = ⟨B,J_B[y]⟩ to S using positive proofs. Thus this row is a singleton, S is fixed, and P with recursive call R is the other intended fixed point. For the unrestricted program every fixed solution different from P supplies a negative trial, by [Key feedback §1](key-feedback.md#1-the-two-lists-and-the-upper-bound). It then equals S since G[x] = B. This is the **original** program for this note. All references to a restriction on ordinary trials allow dropping some of these approvals, leaving Ω in their place. The statement about two classes only applies when every required approval is available.

Use d(U,V) for the least cost from U to a common reduct, with infinity allowed, counting just those parallel rounds with a selected redex whose abstraction and operand can simultaneously specialize to I up to β. Exterior expansions are free. Use the projection, triangle and scheduled waves of [Stored keys §1](stored-keys.md#1-the-price-and-a-serial-test). Write C_α(v) for the ordinal prices starting at C₀(v) = d(B,v). They decrease weakly and

    C_α(v) ≤ C_α(u) + d(u,v).

At a successor we may start from an exterior expansion of B with raw prints replaced by terms q. Each q has a specified comparison q →* T(U), q →* U with T a pair, a finished J and a selected old child U there. Use the actual repeated comparisons of [Free substitutions §4](free-substitutions.md#4-prices-with-unbounded-finite-replacements). At repetition j the sites are the threads of the finished second field and the exposed first keys of all auxiliary pairs. A single g bounding the preceding rank prices of every site in these repetitions pays for the replacements. Add d from this starting key to the target. Keep earlier options and take infima at limits. We impose no bound on the ordinals.

The **cyclic** program keeps these rules and gives one address its own unconditional front of §2. Use ordinary guarded decoding there too. For instance reserve index zero and repeat all other opportunities unboundedly. The lists, B, P and S are recomputed for this program. Proofs and word bounds are always taken in the particular program under consideration.

## 2. Closing the cycle

Fix a closed tag u and form the following finite terms.

    D = λd y z.⟨G[d d y z],J_y[d d (G[d d y z]) z]⟩,
    X(y) = D D y (Ω u),              Φ[y] = G[X(y)].

The G and J templates here are installed at their **arguments**, with their binders fresh. In particular J_y uses y for the threaded key. Up to the first binder the last operand is Ω u, and the deterministic opening gives

    X(y) →* ⟨Φ[y],J_y[X(Φ[y])]⟩.                                        (1)

The extra front of the cyclic program releases **literal X(B)**. When computing the finite string to print, its decoder index is already known. Construct the lists with that index installed, use their finite templates in D and B and form X(B). As in [Key feedback §1](key-feedback.md#1-the-two-lists-and-the-upper-bound) the single recursion on program indices handles the two programs. The code does not call the trial verifier on its own putative fixedness proof.

Expanding opposite ends gives G[X(B)] = B. Thus Φ[B] = B and **now** (1) proves X(B) fixed by congruence, so X(B) = S. The initial bound d(B,B) ≤ k holds. This extra link changes nothing in the proof of the unrestricted upper bound. It also cannot give a saving on the price to the protected point in [Free substitutions §§1–2](free-substitutions.md#2-no-loss-on-a-changing-controller). Indeed put

    W₀ = B,       Wᵢ₊₁ = Φ[Wᵢ],       Xᵢ = X(Wᵢ).

These Wᵢ form a simultaneous system of keys with the Xᵢ as controllers. The old child of Xᵢ is Xᵢ₊₁. The pending operand Ω u cannot match any pending operand of R. Therefore d(Xᵢ,R) ≥ d(B,A*) where A* is the first key at the first pair of R. This comparison uses the exact wrappers in both fields, even before installation. It does not exclude other sources of a merger.

**Why the modification matters.** Even in the original program X(B) is fixed iff Φ[B] = B. Sufficiency was just shown. For necessity, J_B is injective on closed inputs modulo β. Indeed in a finished comparison, equal old positions identify the inputs, and at different positions each input meets a print, necessarily equal to S. Both inputs then equal S. This uses the old wrapper and completion of [the list argument](finite-without-return.md#reading-a-finished-forest). Compare second fields of (1) at B and the fixedness equation. Thus X(Φ[B]) = X(B). Expose both pairs. Comparing their second fields reads the two root threads at a common finished stage, giving Φ[B] = B. Merely requesting a trial on X(B) in the original program would already require the wanted equality. This is why the new link is unconditional.

### The actual repeated proof

Use the common spelling M(y) of [Free substitutions §3](free-substitutions.md#3-what-happens-to-one-link-in-the-residual-squares) with this X. Thus B →* M(B) by a path δ, and Φ[y] →* M(y) by a uniform path γ leaving the one occurrence of y alone. In (1) at B use γ in the selected J child, and use δ under X on the other arm. Both give X(M(B)) as the input. The projected repetitions have the actual thread

    rⱼ = Mʲ(B)

at every site. The uniform part transports the register path unchanged inside M. This proves the formula by induction as in the cited calculation. Thus d(B,rⱼ) ≤ bj for some finite b, for instance the number of β steps in δ. Also Wⱼ →* rⱼ by nesting γ. In particular d(rⱼ,Wⱼ) = 0, which will give a lower bound at rⱼ itself.

## 3. No well-founded substitution saves even one unit

Write hᵢ = d(B,Wᵢ), finite by (1) and the extra link. For **every ordinal** α,

    C_α(Wᵢ) = hᵢ,       hᵢ₊₁ ≥ hᵢ+1,       C_α(rᵢ) ≥ hᵢ.                  (2)

The strict increase follows from [Free substitutions (4)](free-substitutions.md#4-prices-with-unbounded-finite-replacements). We recall the price argument to specify which facts use the special link.

For a driver Y with final operand Ω t until the first binder and opening ⟨G[Y],J_y[Y′]⟩, let H = d(B,G[Y]) be finite. A raw G front v at k satisfies d(v,Y) = H for at least one k, and H ≤ d(v,Y) for every such front. Read the old Y in a finished join. Conversely take the literal link orientation from B with this raw comparison, decoding the back to Ω on the other side. A minimizing front gives

    d(x,Y) ≤ H−k−1                                                     (3)

at its release, by the serial prefix and projection over the remaining decoding. The pending K is impossible on the Y side. The special pair is excluded since its first key B would give H ≤ H−k−1. An ordinary x reaches a pair with a finished J and root thread c satisfying d(B,c) ≤ k by the initial bound. For the added X(B) the root is already B upon opening. Advance x to its pair and compare the root threads by the scheduled waves. We get d(B,y) ≤ H−1. Apply this to Xᵢ.

Now induct on the rank simultaneously for all i. Zero and limits are immediate. For a proposed cheaper new comparison to Wᵢ₊₁ at rank α+1, write g for its site bound and n for the remaining price, with g+n < hᵢ₊₁. The old Xᵢ must meet a replacement q, since a raw match alone costs at least hᵢ₊₁. Use the repeated comparison of q. On projecting at depth j the root thread reads Wᵢ₊ⱼ. Either we can continue at the selected child or an auxiliary first key has to meet Wᵢ₊ⱼ₊₂ by (1). These are exactly [Free substitutions (5)–(6)](free-substitutions.md#4-prices-with-unbounded-finite-replacements). A departure gives

    hᵢ₊ⱼ₊₂ = C_α(Wᵢ₊ⱼ₊₂) ≤ g+n < hᵢ₊₁,

impossible. Staying forever gives hᵢ₊ⱼ ≤ g+n for all j, also impossible. This proves the equality. The last bound in (2) follows by d(rᵢ,Wᵢ) = 0.

This single comparison has no uniform ordinal discount, even at ω^ω and even if the ordinal is chosen separately after looking at each repetition. Its price grows at least linearly. The estimate is compatible with the absence of any saving at A*.

## 4. What finite count forces at every positive power

We prove this for both programs of §1, with or without restrictions on ordinary approvals. Call a closed injection a closed term taking every closed input to a fixed term, reflecting β-equivalence.

**Theorem.** Suppose there is no closed injection. For each integer L ≥ 1 there is a raw G front v at k with release x, both equal to S, with the following property. For all closed z, all integers r ≥ 1 and t = v or x, put

    a = d(Fʳ[z],t),          s = 0 for v,       s = k+1 for x.

Then

    a ≥ s+L       or       a + C_α(G[z]) ≥ s+rL.                         (4)

In the cyclic program this holds for all ordinals α on the same v. In the original program first prescribe any finite m. There is such a v for all α ≤ ωᵐ. There is no growth hypothesis on any sites. No normal form is assumed on either arm.

Consequently, for **any** raw G front w we have d(Fʳ[w],v) ≥ L and d(Fʳ[w],x) ≥ k+1+L for all r ≥ 1. Indeed d(B,G[w]) = 0 by exact orientation. In particular w may be v. For each fixed z the same bounds hold for all sufficiently large r. If any a is finite, injectivity of F by §2 implies z = S since t = S is fixed. Then d(B,G[z]) is finite, so a violation of the first bound is impossible once (r−1)L ≥ d(B,G[z]). There is no dependence on α for this last conclusion.

### A driver and a minimum

In the cyclic program use Wᵢ and Φ from §2. In the original one use Wᵢ = Φₘⁱ[B] and Φ = Φₘ from [Free substitutions §§5–6](free-substitutions.md#5-moving-through-a-whole-block-of-ranks) with tags chosen through the given m so that Φ[B] = B. The no-injection assumption guarantees those choices. At each stage the preceding equation makes the next family fixed. If no tag gives the new equation, none of these fixed terms equals Ω or a print, since all those terms give B under G. For two inequivalent tags a smallest common reduct is impossible. At an application the Ω-headed final operands would agree. At a pair the old G inputs cannot meet prints and give a smaller join, by the [exact old-wrapper argument](fresh-guards.md#4-the-count-and-the-cost-on-every-representative). This would give a closed injection. In both versions Wᵢ = B, d(B,Wᵢ) ≥ i and for the indicated ranks C_α(Wᵢ) ≥ i−1.

Use the literal driver Zᵢ = Z(W_{Li},t₀) with update Φᴸ at a fresh choice of tag t₀. That is, take the half

    λd y z.⟨G[d d y z], J_y[d d Φᴸ[y] z]⟩

applied to itself, the register and Ω t₀. Then Zᵢ opens to ⟨Vᵢ,J_{W_{Li}}[Zᵢ₊₁]⟩ with Vᵢ = G[Zᵢ]. Again these are fixed and some tag gives V₀ = B, by the same no-injection argument. Thus Vᵢ = B for all i. Define

    p = minᵢ (d(B,Vᵢ) − Li) ≥ 1.

Here (3) and the initial thread bound give the lower bound and all terms of the minimum are finite. Simultaneously for every i and every indicated α we have

    C_α(Vᵢ) ≥ p+Li.                                                     (5)

At zero use the definition. At successors argue as in (2). A cheaper comparison cannot depart at j since it would need at least p+L(i+j+1) at the preceding rank. Always staying old would give a common bound on the preceding prices of the W_{L(i+j)} for all j. They grow at least as L(i+j)−1. At limits take infima.

### Following the power

Take i attaining p, and a minimizing raw v with release x in (3) for Zᵢ. This is a valid front since Ω is impossible, and the special pair was excluded. Ordinary releases and the cyclic release are fixed and sent to B by G, so v = x = S. We have

    d(t,Zᵢ) ≤ p+Li−s.

By triangle d(Fʳ[z],Zᵢ) ≤ a+p+Li−s if a is finite. In this last comparison follow the old input from the Z side in each J. At the j-th step, starting at zero, the charged arm starts at the literal layer of F^{r−j}[z], with thread B. The other side's pair is forced. Use the scheduled waves and read the old Zᵢ₊ⱼ₊₁. Each restriction to the old child costs at most the incoming bound. No return to the original z is needed.

If a new pair gives the match at j < r, the thread argument and (5) give

    a+p+Li−s ≥ d(B,Vᵢ₊ⱼ₊₁) ≥ p+L(i+j+1).

Thus a ≥ s+L(j+1). If all r old positions match we have d(z,Zᵢ₊ᵣ) ≤ a+p+Li−s. Applying the literal G template cannot increase d. Hence

    p+L(i+r) ≤ C_α(Vᵢ₊ᵣ) ≤ C_α(G[z]) + a+p+Li−s.

This proves (4).

The same proof starting at S instead of Fʳ[z] gives d(S,t) ≥ s+L. Advance S to its displayed pair at each step without increasing the bound, keeping S in the old child. The first alternative applies eventually since the successive root threads otherwise require d(B,W_{L(i+j)}) bounded. In particular d(S,Zᵢ) − d(B,Vᵢ) ≥ L at the minimizing i by this argument directly against Zᵢ.

## 5. Two ways the test forces infinitely many classes

**A fixedness proof at any power.** In the cyclic program suppose there is an integer b such that each ordinary trial x at k has some closed z, positive r and ordinal α with

    d(Fʳ[z],x) ≤ k+b,        C_α(G[z]) + d(Fʳ[z],x) ≤ k+rb.             (6)

Then a closed term injects the closed β-classes into the fixed set. In particular the count is ℵ₀. The original version has the same consequence if one finite m bounds the ranks by ωᵐ. The first inequality matters when r is large. The starting key in the second can have arbitrarily high cost as r varies. The test includes taking z = x, but allows optimizing z as well.

Indeed under no injection take L > b. In the cyclic program also require L greater than d(S,X(B)), a fixed finite number. The minimizing release in §4 is ordinary by d(S,x) ≥ k+1+L. Both alternatives in (4) now fail. In particular if trials include proofs d(F[x],x) ≤ k, a finite count requires ordinary releases with C_α(G[x]) ≥ L+1 at all indicated ranks. Their own raw fronts have first key at zero price from B.

**High rates within a comparison.** Instead suppose each ordinary trial has a repeated comparison as in §1. At each repetition j and each site c allow a **separate ordinal** α with C_α(c) ≤ k+bj for some common nonnegative integer b. In the cyclic program there is again a closed injection. Use L > b and the ordinary trial forced in §4, increasing L as above. From x compare to Zᵢ with budget n ≤ p+Li−k−1. A departure at repetition j would give

    p+L(i+j+1) ≤ k+bj+n ≤ p+Li−1+bj,

by (5) at the rank of that site. Staying forever would require L(i+j) ≤ k+bj+n for every j, by (2). Both are impossible. Equivalently one can include the cyclic release among the trials for this argument by raising b once to include δ of §2.

There is some flexibility beyond this common linear bound. At the minimizing ordinary trial in §4, put

    low(c) = min_α C_α(c)

over the ranks available in that theorem. The minimum is over a nonempty set of values in the naturals with infinity, and each finite value is attained at some rank. Consider **any** sequence of forward splits starting at x. Each split reduces to a pair with a finished J, selected next input, closed threads and exposed auxiliary pairs with closed first keys. Use the same sites, now at the successive splits. We need no fixedness proof of these intermediate inputs. At depth j, if the selected input was followed at all previous splits, the root thread c must satisfy

    low(c) ≥ L(i+j)−1−n ≥ Lj+k−p.

Indeed advance the charged spelling to this split at no loss. If we do not continue with the designated input, some site c′ there satisfies

    low(c′) ≥ p+L(i+j+1)−n ≥ k+1+L(j+1).

These two bounds follow by the very same restriction and first projection, using (9) of Free substitutions in the original program. They remain necessary if the path is extended depending on the particular comparison.

Consequently for an injection it suffices that for each ordinary trial there are finite walks offering the following certificate for one common L large enough to exclude exceptional releases. Given **any** integer P > 0, some such walk reaches a root at depth j with low(c) < Lj+k−P and every earlier site has low(c′) ≤ k+L(j′+1) at its depth j′. Use P = p in a purported counterexample. Steps after that root may have arbitrary costs. Different walks may witness different P. This version can accommodate jumps in rates and arbitrary restarts by forward reduction. No such walks have been shown for all the trials of the unrestricted printer.

## 6. Bounded costs on any single spelling

Here is a check against reading an asymptotic conclusion into (4). In a program with no closed injection there is a closed Q in the class of S with a **free** reduction to F[Q]. Take the identity-update driver of [Free substitutions §3](free-substitutions.md#3-what-happens-to-one-link-in-the-residual-squares) at B with a merging tag. Existence follows by the same unprinted-tag argument as in §4. The successive self-application and register steps have at least two leading binders in their operators. For the last step its operand Ω t cannot specialize to I. Hence Q →* F[Q] costs zero. This gives d(Q,Fⁿ[Q]) = d(Fⁿ[Q],Q) = 0 for every n.

In fact for any fixed spelling q = S choose one join q →* A ←* Q of respective costs u,w. For **every finite n** all of

    q, F[q], …, Fⁿ[q]

reduce to a single common term at cost at most u+w on each arm. Apply Fⁱ to the chosen join. From Fⁱ[Q] take the free path to Fⁿ[Q]. Its opposite residual out of Fⁱ[A] is free. The resulting terms for 0 ≤ i ≤ n are reached from the same Fⁿ[Q] by paths of costs ≤ w.

To join these last paths, pad them by idling to one common schedule with w paid rounds. For each gap between paid positions take the maximum number of free rounds needed by the finitely many paths, including the initial and final gaps. At a free position take the parallel development of all old free redexes, and at a paid one all old redexes. Each scheduled subset extends to that development by the opposite residuals of the larger set in at most one parallel round of the same or lower cost. This is the [nested-set square](stored-keys.md#1-the-price-and-a-serial-test), contracting inside first and using substitution at a contracted root. Project each remaining schedule over its extension and iterate. This gives the asserted common endpoint with extra cost at most w. The endpoint may change with n.

Thus even the v of (4) has uniformly bounded costs in both directions for its own powers. The lower bound forces arbitrarily high bounds **between spellings**. It also rules out (6) for all ordinary trials of the unrestricted program, since that program has at most two classes. Its ordinary proofs may spend a number of units per repetition depending on the trial, and iterating their own finite comparisons does not give a common rate. The added cyclic link is safe in the separation test and by itself has only one finite rate. The next question is what forces the high-rate comparison of an ordinary minimizing trial to have a saving specifically against A*. No implication from a large cost from B to such a saving has been established. The unrestricted count and the original spectrum remain open.
