# One proof advances guards at unboundedly many addresses

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7864501343) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7864630148) · [Saving](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7864658037) · [Checks](../reviews/fresh-addresses.md)

In the two-list proposal each new front of the first list at address j has a compulsory chain of j+1 identity applications. The second list carries the first list as a parameter. How many of the chains can a single repeated fixedness comparison advance?

**For every c ≥ 1 one comparison pays c steps at each of two new fronts at every address j ≥ c−1.** Both paths from the input can have bounded individual length, 35 and 18, independently of c. There is just **one** charged contraction on the latter path. The comparison depends on c. It works at all depths without a supplied stream. A separate open specialization shows the cost bound in [Fresh guards §5](fresh-guards.md#5-the-original-obstruction-inside-an-index) for an open base at Nₘ is sharp even after arbitrary finite advance on the default key, taking m=c−1.

We also compute the saving at the protected target *if* the targets coincide. The results concern the version with unrestricted negative trials, which has at most two closed fixed classes. They neither imply a merger nor prove separation. [TLCA 25](../research/problem.md) remains **open**. These are ordinary proofs, with partial computational and Lean checks as indicated in the review.

## 1. The two fields

Use the notation and assumptions of [Activation order §§1–3](activation-order.md#1-what-is-repeated) and [Fresh guards §1](fresh-guards.md#1-operators-and-prices). All terms are finite. Write I = λv.v, K = λu v.u, K′ = λu v.v, Ω = (λv.v v)(λv.v v), ⟨x,y⟩ = λs.s x y. The brackets here denote literal insertion, with the indicated sharing of bound names. Write Iᵐ in an operand list for m **separate arguments** I.

    B = G[Ω],                  F[x] = ⟨G[x],J_B[x]⟩,
    Nⱼ = λh.h Iʲ⁺¹,           s(t) = λh.t h I,              V(t) = t I C t K.

Use normal front code C as in the references. All backs release Ω. Call front j valid if V(Nⱼ) can reach a binder. Else it releases Ω. Valid addresses are unbounded in this schedule. For instance the ordinary inert-tag driver Q(B,u) of [Fresh guards §2](fresh-guards.md#2-the-mandatory-cost-of-one-more-layer) passes the pair tests with its permanent inert last operand, and one may pad or vary u. All we need for this assertion is the unrestricted schedule.

For reference, with a bound by the enclosing field, put

    Dₜ = g f g t,       Hₜ(M,v) = f f g t (a M) v,       Lₜ(M) = Hₜ(M,Dₜ),
    G[x] = λa.L_{N₀}(x).

The installed generators take the following blocks, with the index s(t) to be normalized. Write U for the back program.

    Hₜ(M,v)  →⁵  Hₜ(V(t), L_{s(t)}(M) v),
    Dₜ       →³  L_{s(t)}(U(t)) Dₜ.

In particular, at the same stage two consecutive fronts first place M in the first child, then insert a new first child **beside** that child. M now occurs in the second child. We will always continue there. In J_y[x] call the two initial occurrences of y the sites, in the first stage and in its terminal.

Use the comparison and repetitions

    a : x →* T[U₀] ←* F[x],       b : x →* U₀,
    e₀ = id,       eₖ₊₁ = b followed by (eₖ/a) restricted to the old J child U₀.  (1)

Here a as a path is distinct from the letter bound in G. Projection p/q uses complete developments of residuals of the individual steps of p across q. Keep empty groups for order. Our T exposes the initial pair. Its G copy is left alone during a, and its J has no additional blocks. We compute eₖ/a at its two sites, before optional additional work.

## 2. Two fronts and a variable base

Fix c ≥ 1, set m=c−1 and use an additional free variable z. Put

    θᵢ(z) = λh.z (h Iᶜ) Iⁱ,             η(z) = λv.z v I,
    Pᵢ(z) = z I Iⁱ C θᵢ(z) K.

Both s(θᵢ(z)) and θᵢ(η(z)) contract in one step under the binder to θᵢ₊₁(z). Also θᵢ(I) contracts there to N_{m+i}. In the print we can take

    V(θᵢ(z)) → z (I Iᶜ) Iⁱ C θᵢ(z) K →ᶜ Pᵢ(z).                         (2)

Write θᵢ,Pᵢ with the argument suppressed and put

    Aᵢ[M] = H_{θᵢ}(Pᵢ, L_{θᵢ₊₁}(Pᵢ) (M D_{θᵢ})),
    rₙ    = λa z.A₀[A₁[… Aₙ₋₁[L_{θₙ}(Ω)] …]],
    push(r) = λa z.A₀[r a η(z)].

Thus r₀ has no A frames. Define πᵢ : rᵢ →* rᵢ₊₁ on the last stage. Use two front blocks, each followed by the two successor contractions for its new child. Do the first step of (2) at each of the two new prints, then the c steps at each. Use the newer before the older in each pass. The length is 2(5+2+1)+2c. Define γᵢ : push(rᵢ) →* rᵢ₊₁ by supplying the two arguments of rᵢ then normalizing the introduced η applications, including those at the heads of the P terms and in their decoder indices. In particular γ₀ has length four.

**Projection.** Projecting push(πᵢ) across γᵢ gives πᵢ₊₁. The reverse projection gives γᵢ₊₁ up to commuting disjoint work, allowing groups of copies. To see the whole square, first supply the arguments. This substitutes for the free letters in the body. At the last stage each index has one introduced contraction

    λh.η(z) (h Iᶜ) Iⁱ → λh.z (h Iᶜ) Iⁱ⁺¹.

It copies at the front steps to exactly the resulting indices and prints using that index. A successor contraction just replaces h by the local variable of the successor and adds I on the right. In a print the numeral step replaces h by I. During the last c steps the introduced application then has argument I Iʳ for some 0 ≤ r ≤ c, used exactly once in η(z). Thus moving the introduced contraction across these steps keeps every one of them and adds a trailing I. No program behind the chain is used. The other frames have disjoint contractions. This verifies both projections and works for every prefix of πᵢ, including the stops within a chain.

**Specialization.** In B, take one front on the original Ω at each address less than m in order, always normalizing both successor indices and leaving the prints raw. In the resulting field replace the final L_{Nₘ}(Ω) by r a I to define Site(r). Let δᵢ be the path from Site(rᵢ) supplying the two arguments and contracting just the applications introduced by substituting I for z, as above. Again δ₀ takes four steps. Write Wᵢ for its result. In particular W₀ is the displayed expansion from B.

The same projection now gives Site(πᵢ)/δᵢ from Wᵢ to Wᵢ₊₁. Instead of adding a trailing operand, the introduced contraction passes its argument unchanged. Thus this path does the actual two fronts at j=m+i, the index normalizations, and

    V(Nⱼ) → I Iᶜ Iⁱ C Nⱼ K →ᶜ I Iⁱ C Nⱼ K                            (3)

at both new positions. The reverse projection is δᵢ₊₁ up to the same conventions. This also proves B →* Wᵢ for all i. In (3) no step is taken on the following C.

## 3. One comparison for all depths

Take any closed u and o = Ω u. With literal substitution in the templates put

    Y = λy p t.⟨G[y y p t], J_{Site(p)}[y y push(p) t]⟩,      X(p) = Y Y p o.

Start with x = X(r₀). On a use the three controller steps, δ₀ at each site and γ₀ at the old child's register. This gives sites W₀ and child X(r₁). On b use π₀ inside x. On the F side use B →* W₀ twice, and b on the old J input. This proves (1), hence fixedness. On projecting eₖ over a, its register path copies to both sites and to the push argument. It also copies into G, outside the designated positions. The squares of §2 now give, by induction,

    eₖ runs π₀ … πₖ₋₁ inside x,          eₖ/a gives Wₖ at each site.          (4)

Indeed the old child receives π₁ … πₖ. Prepending π₀ gives the next assertion. Neither the input nor its comparison changes with k.

### Slow playback

We can bound even the individual lengths on x independently of c. Set L=1+2c. Split π₀ into L edges

    M₀ = r₀ →* M₁ → … → M_L = r₁,

putting the first 16 structural steps on edge zero, and one I I on each subsequent edge. Continue through π₁,π₂,… with the same subdivision. Thus M_{nL}=rₙ. By §2 pushing the path from M₀ to any Mⱼ and projecting over γ₀ gives the edges from M_L through M_{L+j}. The statement includes the empty path. All path statements allow empty groups and commuting disjoint operations.

Store a list with a variable tail. Inline all three templates

    p = λt.⟨M₀,⟨M₁,…,⟨M_{L−1},t⟩…⟩⟩,
    read(q) = q I K,        rot(q) = λt.q ⟨push(read(q)),t⟩ K′.

In each entry j=1,…,L−1 replace just the I I contracted by its **own** next edge by the same fresh variable w. Call this list p[w] and put p* = (λw.p[w]) (I I). In Y use Site(read(p)) and rot(p) in place of Site(p) and push(p) respectively, with p here the bound formal parameter. Use the resulting X and take x=X(p*).

* On b contract the shared I I, substitute, then do the initial 16 steps in entry zero. This takes 18 steps and leaves the register with entries M₁,…,M_L and the same variable tail.
* On a start with the three controller steps. In each site substitute in p* **without** contracting I I, perform the read (four steps, including the supply of the tail) and apply δ₀. In rot unmask both copies of p*, use four steps to select the tail with the new last entry, four to read entry zero there and four for γ₀. Thus a takes 3+2(1+4+4)+(2+4+4+4)=35 steps. The old child agrees literally with b's endpoint. Again the two sites read W₀. The F arm works as before.

For the price of [§4 below](#4-the-price-of-the-new-field) just one step on b is charged. The mask substitution has two leading binders in its operator. Exterior blocks are free as in [Stored keys §1](stored-keys.md#1-the-price-and-a-serial-test). This also applies with the open index. For a successor or a print the operator θᵢ(z) cannot be made I. On supplying I or K′ the nonempty string of c operands to h gives the same result in both cases, whereas I separates the two.

Here are details that matter for the ordering. Read eₖ in the register after projecting over the single unmasking p* → p. At position j, 0 ≤ j < L, the resulting entry path consists of precisely the k edges starting at Mⱼ. This is empty for k=0. For the induction, the first b projected across unmasking loses its substitution. Its I I is copied to all and only the marks, in one group, followed by the structural steps in entry zero. Hence every entry receives its first edge. The rest of eₖ₊₁ is the restriction of eₖ/a. Under the unmaskings and rotation, old position j+1 supplies the next k edges at j for j+1<L. The tail parameter goes through once. Only old entry zero supplies the k edges at the new last position, by push and projection over γ₀. These are the edges starting at M_L, just as required. There is no requirement that updates in *different* entries occur in list order. In the two site reads only the path at zero survives. Using δ₀ gives

    e_{nL}/a gives Wₙ at each site, for every n.                            (5)

### Negative tests

Both proofs give actual inputs to the unrestricted negative schedule by the [argument for finite lists](activation-order.md#2-any-finite-path). In the repeated squares, work on the old child is confined to its register. Factoring the openings with the controller steps first leaves the next old payload in the form Y Y q o even with pending reductions in q. There is no auxiliary J payload. Every such child represents x by reduction or the projection squares. Before the first binder the last operand stays a reduct of Ω u, so it cannot be the normal abstraction E at the end of the protected application P. After the first binder an application cannot be reached. Exact weak-head factorization gives the exclusion also for early stops. Use these factorizations through the finite number of tests in [Stored keys §3](stored-keys.md#3-the-negative-trials), and choose a padded index for the finite evidence. There is **no** uniform bound here on that index, or on the lengths on the F side. The inputs represent the default class. Their different projected paths are not certificates of different fixed classes.

## 4. The price of the new field

Use the directed price d of [Fresh guards §1](fresh-guards.md#the-cost). In a parallel round charge one if some selected redex has abstraction and operand simultaneously closable to I modulo β, zero otherwise. Measure the minimum price from the left term to a common reduct with the right term, giving infinity for no join. The other arm costs nothing. Upper bounds persist under advancing the left term by residual projection.

We use two forest facts from [the same section](fresh-guards.md#reading-joins).

1. From a finished field one can continue a proposed priced path to a finished tree by the scheduled waves, normalizing updated indices. For a new print, read the bound from the raw print at the correct numeral. For an existing payload, read the bound from its actual spelling. In either case the path within that wrapper spends at most the original total. The waves can be realized by first doing any work on old payloads, then completing the exterior generator blocks and normalizing new indices, with fresh prints left raw that wave. Projection across the completion preserves the remaining price. Arbitrary steps inside payloads after their birth are allowed.
2. Factor the path on the opposite arm to that very endpoint. Every old payload survives in a distinct wrapper, subject to internal reduction only. In a fixed subtree, expansions keep its old payloads inside it. A later front at an ancestor inserts a sibling. It does not place the old subtree any deeper.

**Theorem.** For each n, d(B,Wₙ) ≤ c. For every fixed closed Y =β B,

    d(Y,Wₙ) ≥ c for all sufficiently large n.                             (6)

If B →* Y there is eventual equality. In particular no fixed advance, however costly, saves even one unit on all the Wₙ.

For the upper bound perform the exterior work first and do the numeral steps. Then do the remaining c steps simultaneously in the separate chains. The claim for a reduct Y follows by projection once we have (6).

For the lower bound advance Y to a common reduct with B and finish the field from B there, using cofinal waves. It suffices to prove the bound at this finished spelling. Take ℓ ≥ m strictly beyond the depth of this finite tree, counting the root at zero. For each valid i ≥ ℓ let Tᵢ be the number of deterministic weak-head contractions from V(Nᵢ) to the first binder. Choose a valid j ≥ ℓ with **least** such Tⱼ. The set is nonempty by §1. Take n with m+n>j.

There are two wrappers with the advanced spelling (3) from address j in Wₙ, in a single subtree rooted at depth ℓ. After further reductions each payload still has weak-head time at most Tⱼ−1−c. For clarity, time to the first binder cannot increase under reduction. Induct on this time. Work short of the original head contraction reduces only its body, operand and further operands, and can be repeated after that contraction by substitution. If the head is taken, continue the induction on the rest. If it is still pending, take it once and use the same induction. An initial binder persists. See also the [two-test argument](selector-comparisons.md#L288).

Suppose a join from the finished spelling cost p<c. Continue the join by the waves of fact 1, reading Wₙ by fact 2. Consider the depth-ℓ subtree containing the two wrappers in the common tree. It had to be created on the priced arm. At birth it received just one payload, by a front or back at ℓ−1. No other payload from above ℓ can enter it. Thus at least one of the two matched payloads has to come on that arm from a new print at an address i ≥ ℓ. The print must be valid, since Ω has no common reduct with a term admitting a binder. Hence i+1 ≥ c and Tᵢ ≥ Tⱼ. The unique redex rule before release leaves time at least

    Tᵢ−1−p ≥ Tⱼ−1−p > Tⱼ−1−c.

This contradicts the reading of the *same* payload. The second advanced copy is essential to this counting argument. One copy could have met the single incoming payload. This proves (6).

For example there is an infinite subsequence of the Wₙ with directed price c from each member to every later member and zero in reverse. Use (6) at the finitely many members already selected, and Wₙ →* Wₙ₊₁. We have used no hypothesis about the protected point.

### Literal specialization

We can also attain the changing-base bound of [Fresh guards §5](fresh-guards.md#5-the-original-obstruction-inside-an-index) **before** any work after specialization. Take as open field the prefix down to m in §2 with L_{t₀}(Ω) at the hole, where

    tᵢ(z) = λh.z (h Iᶜ) K Iⁱ.

It has two fillings z=K and z=λp q.p I giving initial indices Nₘ and N_{m+1}. Run the same n pairs of fronts there, with ordinary successors normalized to tᵢ₊₁. At each print use the analogue of (2), stopping at z I K Iⁱ C tᵢ(z) K. Call the **literal** result after substituting K for z, without any further steps, Vₙ*. This is an actual open reduction followed by substitution.

Now Vₙ* →* Wₙ at price zero. At each changed index and each worked print we need only K R K → (λq.R) K → R, with q fresh. The first step has a two-binder operator, the second has operand K. Consequently

    d(Y,Wₙ) ≤ d(Y,Vₙ*) ≤ c    if B →* Y.

The second bound follows by using Wₙ as endpoint for B and projecting. By (6) both bounds are equalities eventually. The same proof starting directly at address m, omitting the prefix, gives the statement for a field starting at Nₘ. The depth count there starts at m.

The extra K matters. With the original θᵢ and z=I the open print after substitution still starts with **I I** followed by i further copies of I. Normalizing just the decoder index on that arm, it can already meet the raw print after c−1 paid steps. Thus (6) applied after δ alone would not establish sharpness for a literal specialization.

## 5. Exact saving on a protected comparison

Suppose v is closed, admits a binder and has no application reduct with final operand K. These conditions hold for P by [Stored keys §1](stored-keys.md#1-the-price-and-a-serial-test). For valid j put

    Zⱼ = I C Nⱼ K,      hⱼ = j+1 + d(Zⱼ,v),        Aₙ = {j : m ≤ j < m+n}.

Use ∞−c=∞. Then

    d(B,G[v])  = minⱼ hⱼ,
    d(Wₙ,G[v]) = minⱼ (hⱼ − c·[j ∈ Aₙ]),                                 (7)

both minima over valid j. Here Zⱼ is the **spelling immediately after the identities**. Replacing it by the decoded result in both directions would need an extra argument.

For the lower bounds finish the priced arm and read the old v on the opposite arm. It must match a valid front, since backs and the original Ω cannot meet v. A raw front has to perform at least j+1 identity steps, or j+1−c if already at (3). Until the last such step the only redex is the corresponding I I after the numeral contraction. Every earlier stop ends in K. Thus these steps cost separate rounds and the remainder costs at least d(Zⱼ,v). Previously raw slots at j in Aₙ would only raise this estimate.

For the first upper bound insert a single front opposite a back at the chosen j, moving the original inputs down with matching front blocks at preceding stages, as in [Serial projection §5](serial-projection.md#5-unbounded-distance-bounded-saving). Put the chosen join with v in the matched slot. On the other arm the back decodes to Ω. This works also from Wₙ for any j outside Aₙ because Wₙ is a reduct of B.

For j in Aₙ follow the same expansions as in Wₙ up to j on the G[v] arm. At j take **one front and one back** on that arm. Its root print matches the newer advanced print after the free-to-us work on that side. The first child carries v and matches the older advanced print, with the remaining j+1−c identities and the chosen join. The back in the second child releases Ω, allowing the remaining expansion from the old Ω to be copied there. Thus no other wrapper needs paid work. This proves (7), including the case of no finite summand.

In particular if h=d(B,G[P]) is finite, the minimizing addresses for v=P form a nonempty finite set J, since j+1 ≤ h there. For each c ≤ 1+max J the comparison eventually gives **all c units of saving** at G[P]. Choose a minimizing address at least m and use (7). For larger c no minimizing address is in range. The saving cannot then reach c. Neither the comparison nor its reductions use J.

**Remaining question.** Can one comparison do unbounded work on the compulsory chain of a single new front as its address increases? A single changing open base of the kind used here has the finite bound of Fresh guards §5. A solution by separation would also have to control the comparisons *after* the guards, including computation in previously released terms, relative to the actual approval indices. Equations (6) and (7) alone do not supply such a control.
