# Expensive comparisons below every spelling of one fixed class

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7822911710) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7823096718) · [Two markers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7823223933) · [Review](../reviews/synchronous-phase.md)

Consider the [proposed swap](moving-phase.md) with every genuine fixedness proof released. Can we follow the old input at a join and use its fixedness proof at a bounded extra price by taking complete developments? There is a problem **even for reducts of the unique fixed point in the very list used for the swap**. It also affects operators with an external program reading their input inside a list.

All terms are finite, in pure λβ. All fixed counts concern closed classes including divergent terms. Write d(X,Y) for the least number of parallel β rounds from X to a common reduct with Y, allowing arbitrary work from Y and infinity if there is no join. Use literal substitution in a template F[z]. Each application of a closed operator is an example. A zero has no abstraction reduct.

## 1. A necessary condition on any finite count

Suppose there is an open β equation

    C[F[z]] = L(E[z]),

where C is a closed unary template, L any [literal list](finite-without-return.md#2-normal-generators), and E the identity or a finite spine of literal Church pairs with one hole and closed side fields. Use the actual L abstraction. This includes the spine indices and endpoints of [Fixed endpoint](fixed-endpoint.md#3-charging-a-match-between-different-colours), with normal generators as there. No restriction is placed on what the list prints. We allow C and F to duplicate and apply their arguments. For (1) we allow more generally **any** unary E preserving need of a variable and satisfying d(X,Y) ≤ d(E[X],E[Y])+u on closed terms for some constant u. An open left inverse suffices for both conditions by substitution and the directed triangle. For literal pair spines take u = 0.

**Theorem.** If F has finitely many fixed classes, there is one fixed class A such that for **every** spelling q in A and every natural n some reduct R of q satisfies, simultaneously for all j ≥ 1,

    d(R,Fʲ[R]) > n,              d(Fʲ[R],R) > n.                         (1)

The same A works for all such observations. If F itself is literally L(E[−]) with E the identity or the stated pair spine, we can require

    d(Fⁱ[R],Fʲ[R]) > n           for every i,j ≥ 0 with i ≠ j.           (2)

For the fixed-proof program of Moving phase, A is necessarily the class of p, regardless of the fate of the swap. Hence neither direction in (1) gives a global low price on reducts even for that particular single fixed class. Identity alone has price zero on every spelling. The list hypothesis matters.

The point is the quantifier over reducts of an arbitrary spelling. [Long individual delays](join-cost.md#2-the-forced-initial-steps) by themselves would only give new representatives. We put **two different markers in one reduct**, forced to occupy separate positions after C but forced to occur together inside one position after C composed with a positive power of F. The proof also gives a way of falsifying a finite count when the stated unboundedness fails. We have no proof of failure in general. [TLCA 25](../research/problem.md) remains open.

## 2. Where the two marks go

Say an expression needs z if no reduct omits z, equivalently no representative omits it. The old operand of L survives inside a wrapper a M with the local a free, in a single slot on every [finished continuation](finite-without-return.md#reading-a-finished-forest). Thus L(E[M]) needs z whenever M does. The observation equation implies that F preserves need, by substitution. In particular all positive powers need the input.

Write I for identity. Guard the closed operator λx.F[x] by replacing applications A B recursively by e A′ B′ to get Tₑ normal with e free, T(I) →* λx.F[x] at e=I. Use positive h and separate dummy operands:

    Bₕ = λu₁…uₕ d e t.e Tₑ (d Iʰ d e t),         Yₕ(t) = Bₕ Iʰ Bₕ I t.

Then Yₕ(t) →* F[Yₕ(t)] leaving t untouched in the recursive operand. Also Yₕ(z) needs z. Indeed advance in waves starting with full parallel development. Finish each surviving marked Y call by the displayed restart through e and t and leave the resulting I T(I) applied to the new call. This extends that development since Bₕ is normal and the first contraction still leaves the outer application to t. Exterior contractions carry the mark whole. Replacing new calls by a fresh input after r waves gives a term equal openly to Fʳ of that input. Thus some mark survives, and cofinality excludes loss of z on any path. This is the [single-row erasure argument](open-transport.md#2-keeping-the-whole-open-family-apart).

Take Ω = (λx.x x)(λx.x x). For infinitely many distinct closed normal numerals i put

    Oᵢ(x) = Ω i x,    Dᵢ = λd.Oᵢ(d d),    Uᵢ = Dᵢ Dᵢ,    Uᵢ(k) = Oᵢᵏ(Uᵢ).

Every reduct of Uᵢ(k) is Uᵢ(l) at l ≥ k. At most one new frame can be added in a round. The Ω steps are self-steps. A reduct cannot contain Uⱼ(l) for a different j, since it contains no Ω j subterm.

For each i choose a fixed class attained by Yₕ(Uᵢ) at unbounded h. By finiteness there is one A chosen twice, at i ≠ j. Fix these choices **before** specifying the observation. Choose one g with Y = Y_g(Uⱼ) in A. The open conversion from C[Y_g(t)] to L(E[Y_g(t)]) has a join at some fixed budgets, say b on the first arm. This follows by the restart and the observation, with t free. Let c bound the path on the L side of an open join witnessing the observation at z. Choose h > b+c+u with Yₕ(Uᵢ) in A. Minimize

    d(Yₕ(Uᵢ(k)),Y) = a

over k. Take the witnessing paths to J. Mark the original last operand independently on either path. All surviving copies are zeros, with at least one by need. A marked subterm cannot act as a binder. Thus it may be carried intact, advanced internally, copied or erased. The two readings of J give disjoint sets of marks by the incompatible numerals.

**Charging only one side.** The first path spends h rounds removing dummy binders. Until then only the tag and the leftmost redex can move. The syntax cannot contain a mark of the second kind. Its proper closed subterms outside the tag are normal or have an abstraction reduct, and the entire term has a last operand of the first kind, incompatible with the second kind. More explicitly the only additional prefix ending at the supplied I immediately before that tag can still expose the t binder. Hence no such stage can be J. This leaves at most a−h rounds from the restart stage with an advanced input Uᵢ(k′). Put X = Yₕ(Uᵢ(k′)).

We claim there is a continuation from C[J] to an endpoint W of paths

    L(E[X]) ⇒ at most a−h+b+c rounds ⇒ W ←* L(E[Y]).

All marks of the first kind from J still present there are inside the first reading's old wrappers. All those of the second kind are inside the second reading's old wrappers.

Here are details of the two simultaneous readings.

1. Use the open join at g, filling t by Uⱼ. Project the path C[Y] →* C[J] over the b rounds by a parallel rectangle. This extends C[J] by at most b rounds to an endpoint reached from L(E[Y]). The surviving second marks lie in the old operand reading, since the path on the L side starts with them all there. Carry the first marks from J along this continuation too.
2. From C applied to the restart stage with advanced input, we now have at most a−h+b rounds to that endpoint. From the same source restart inside C to C[F[X]], then take the source arm of the observation join. Project the charged rounds over this path. The resulting extension, of unrestricted length, gives W at the claimed price from L(E[X]) after prepending the L arm of length at most c. Both paths to the observation join keep the tag free before specialization. The surviving first marks are in the corresponding old reading. Preserve the second reading on this last extension.

For precision, each rectangle can be made with just its indicated colour marked. Treat the whole Uᵢ(k) as a constant carrying k, with a parallel rule to itself or to the next index. This reproduces every actual round on a marked source, and substitution acts trivially on the constants. The parallel diamond proof is unchanged, with the constant fork joined at the larger index. Equivalently develop a marked constant by one frame, so either permitted choice reaches its development in one round. Open joins with a free tag specialize with these constants and leave them unchanged. Forgetting them gives literal β paths. On an extension chosen by one reading, replay the ordinary path from the other reading, tracking that reading's marks. The two sets can never overlap, by the shape of the zeros. No matching of histories of two arbitrary reductions is assumed.

**Separation.** Old wrappers cannot coincide at W. Otherwise strip the common a and use reflection for E. The whole old operand reduces within its side's budget, including at unfinished stages, by parallel substitution as in [Moving phase §5](moving-phase.md#5-exact-periods-and-two-exact-rates). This would give d(X,Y) ≤ a−h+b+c+u < a. Nor can the wrappers nest, since their operands are closed and the local a is free. Distinct wrappers stay disjoint under a common continuation, since a is never supplied. Finish to a common forest by cofinality. Each old wrapper travels once in its finished reading. Hence surviving marks of the two colours occupy **different slots**. Each colour survives since replacing its marks by a variable gives the open observation of a Y call that needs that variable.

## 3. Moving to any spelling and testing all powers

Take q in A. Join q with J at T. Follow both sets of marked zeros from J to T. Replace the marks by fresh x,y according to colour. We get J(x,y) →* T(x,y) openly, omitting the internal steps of whole marked zeros. In particular

    T(x,Uⱼ) = Yₕ(x),          T(Uᵢ,y) = Y_g(y).

Each comes from one original path, restoring the opposite zeros up to internal reductions. Thus each variable is needed independently, also after any power of F and after C. For C use fixedness on each open axis and the observation.

Lift the path from C[J] to the finished forest of §2 with both letters free. The marked zeros are inside slots. Join this open result with C[T(x,y)] by confluence from C[J(x,y)]. Finish by further forest advances. This gives a fixed open path

    C[T(x,y)] →* B(x,y)

to a finished forest in which x and y occupy separate slots. Exterior moves never merge or split existing slots, and new prints are closed. Both letters are needed. The bound on this path may depend on q.

For m large enough put R = T(Uᵢ(m), Uⱼ(m)), inserting one whole advanced zero for each variable. This is a **reduct** of q, since all tracked copies in T can advance to this common index. Every reduct of Fʳ[R], r ≥ 0, retains both kinds of advanced zero, by lifting at the two zeros and using need. So does E[Fʳ[R]]. In the filled B the two kinds persist in separate slots on any finished continuation.

**Bounding a single side.** Fix N. Use N [cofinal forest advances](finite-without-return.md#cofinal-finite-forests) from B(x,y) and separately from L(z) with z free. Each wave completes the old exterior blocks and fully develops the old payloads. A join charged at most N on that side can be continued to the chosen finished forest there. For B filled by the advanced zeros this schedule still works, developing every surviving zero internally in each wave. No redex can cross into one as an applied abstraction. For L(z) the entire old operand is protected by the wrapper a, so arbitrary fillings are likewise developed independently. Both open forests are independent of m and of the power.

Choose m larger than their sizes and all required starting indices in T. In the first forest **no one slot contains both** a Uᵢ(k) and a Uⱼ(l) with k,l ≥ m. Each slot has at most one colour of inserted zero. A chain of the other colour cannot cross such a zero, since neither can contain the other. Nor can the chain fit entirely in the open syntax. In the second forest every slot except the old one is too small to contain either long chain.

Compare the filled B to L(E[Fʳ[R]]) for any r ≥ 0. If B is charged at most N, finish on that side. The opposite old slot contains both kinds by retention, contradicting the first forest bound. If the list is charged at most N, finish on the list side. Two separate positions on the B side require long chains and at most one position can supply them. The finished readings use ordinary forest factorization, with no restriction on where the original comparison stopped.

Given a comparison in (1) at price n, apply C, use the fixed open path to B and change C[F[−]] to L(E[−]) by the observation. The directed triangle gives one of the forbidden prices with r = j−1 and N equal to n plus a constant covering the open paths. The order of choices was q, the open path, N, then m. This proves (1).

**Literal F.** Use the identity or pair spine for E. If two positive powers compare at price n on one side, finish on that side. The old positions must agree, as the uncharged old slot contains both kinds and no fresh charged slot can contain either. Thus they already coincide at the original endpoint, since disjoint wrappers stay disjoint and their operands are closed. Strip the wrapper and E there, retaining the same price. Repeat until one exponent is zero and use (1). This proves (2). For a general observation, any fixed finite bound on the smaller exponent can be handled by increasing N to cover that many conversions and reflection costs. We have no uniform bound on these costs as the smaller exponent increases.

## 4. What synchronization would require

Write Δ for full development. For a parallel round M ⇒ N the triangle gives N ⇒ ΔM. Applying it twice gives ΔM ⇒ ΔN. In particular a comparison of q with F[q] is still available at the same two budgets between Δᵏq and Δᵏ(F[q]).

Suppose R has a join with Δᵏq at budgets r,s respectively, and d(q,F[q]) ≤ c. Then

    d(R,F[R]) ≤ r+c+s.                                                  (3)

Indeed F[Δᵏq] reduces to Δᵏ(F[q]). For one step complete the parallel round from F[q] to F[Δq] by the triangle. Iterate using monotonicity. So d(Δᵏq,F[Δᵏq]) ≤ c, since that extra work is on the uncharged side. Apply the directed triangle twice. [Lean stdin](../experiments/synchronous-phase/trace.py) checks this for any function preserving parallel reduction. It does not assume a uniform price from F[Δᵏq] to Δᵏ(F[q]).

By (1) there are reducts below every spelling in A for which **every** such synchronization costs r+c+s > n, even allowing a change of q. This includes reaching a literal Δᵏq with s = 0. An arbitrary reduct of a released fixed point and an exact complete development have different guarantees.

**A separate test of adding prices.** Take W(x)=λs.s x, P=λr s.s(r r), U=P P. Put

    q = ⟨U,U⟩,        A = ⟨Wⁿ(U),U⟩,        B = ⟨U,Wⁿ(U)⟩.

Use the literal pair update G[z] = ⟨z (λx y.y), z (λx y.x)⟩. After three complete developments Δᵏ(G[q]) and Δᵏq coincide literally, and likewise Δᵏ(G[A]) and ΔᵏB for all k ≥ 3. Yet the minimum **sum** of budgets at a single join from ΔᵃA and ΔᵇB is

    max(0,n+b−a) + max(0,n+a−b) ≥ 2n.

Each register can only add a wrapper, at most once per round. Bring the smaller counts up to the larger counts independently. The joins of A and B separately with q at offset zero cost n each. Changing offsets therefore cannot generally turn the two comparisons into one of price n plus a fixed allowance. This is a control for the price argument outside the list.

## 5. What a collapse of the delayed swaps would cost

Use the **fixed-proof** schedule of [Moving phase §§1–2](moving-phase.md#1-two-schedules) with the [sparse placement](fixed-endpoint.md#3-charging-a-match-between-different-colours) saving at least s(c) = (c+2)² for each fixed-proof print at certified sum c. Take h ≥ 1 and Hₑ the guarded F layer of [Moving phase §4](moving-phase.md#4-two-delays-on-the-same-orbit). For distinct closed normal b₀,b₁ put

    Nᵢ = λu₁…uₕ r₀ r₁ e t.Hₑ[r₁₋ᵢ Iʰ r₀ r₁ e b₁₋ᵢ],
    Pᵢ = Nᵢ Iʰ N₀ N₁ I bᵢ.

Both generators are normal. Each Pᵢ reaches H with e=I and input P₁₋ᵢ, then F[P₁₋ᵢ]. If the phases meet, they are fixed, hence equal to p. Neither can equal a surviving name. Otherwise minimize d(X,Pᵢ) over such names X and hits. At the binder remove the guards, adding at most one to the left price. As in Moving phase §2 the only possible crossing of the excess colour on the X side is to the old input, and the saving on that action exceeds one. This contradicts minimality. Thus a proper cycle here adds **two unlisted classes** to the square.

Write ℓ for the least sum of parallel budgets at one join. Assume collapse. Let D be the minimum of

* ℓ(Pᵢ,V) over both phases and all names V including p,
* ℓ(Pᵢ,q)+s(c) over both phases and all released certificates q=F[q] at price c.

Against a literal binder we save at least h in joint price on changing Pᵢ to F[P₁₋ᵢ]. The h dummy steps and then the first recursive parameter cost h+1 consecutive rounds since there is just the initial redex at each step. Factor the rest to the first binder by [exact budget factorization](../formal/FrontierResearch/Directed/Budget.lean#L81), and remove the two guards together at cost at most one on the other arm. Between P₀ and P₁ both deductions apply before guard removal. At any application before the binder the last operands are still the distinct normal bᵢ by head factorization, so no join stops there.

Follow the **old** packet of that F layer. If it meets a print, the [joint deduction](fixed-endpoint.md#forcing-both-charged-prefixes) on the raw packet against this literal packet leaves a comparison to a name or a release q, saving at least s(c) in the latter case. Thus the price before this crossing was at least D. No charge between two copies of the same raw print is required.

A named opponent has no old tag 0, so ℓ(Pᵢ,V) ≥ D+h. The minimum uses a certificate. Write u = ℓ(Pᵢ,q) = D−s(c). Change q to F[q] at extra cost c. A printed crossing would give D ≤ u+c−h, impossible. The old inputs must meet, so

    u ≤ ℓ(P₁₋ᵢ,q) ≤ u+c−h,                 c ≥ h.

For J = ℓ(P₀,P₁) matching the old inputs after both deductions would give J ≤ J−2h. A print is forced instead. Going via q in the opposite estimate gives

    D+2h ≤ J ≤ 2u+c−h,       D ≥ 2s(c)+3h−c ≥ 2s(h)+2h,
    ℓ(Pᵢ,p) ≥ 2s(h)+3h.

More generally take Q₀,Q₁,… with ℓ(Qⱼ,F[Qⱼ₊₁]) ≤ c₀ < h uniformly. A finite comparison to Q₀ must eventually cross a print because each old match saves h−c₀. Hence ℓ(Pᵢ,Q₀) ≥ D+h−c₀. This covers attempts to transfer a collapse through arbitrarily many cheap layers.

The proof permits increased computable savings s if s(c)−c is nondecreasing. Choosing the padding by waiting for the very collapse under test could omit required fixed-proof releases. A large lower bound alone gives no contradiction.

**Stop and next question.** Freeze descent by synchronizing arbitrary matched reducts at bounded additional cost. These estimates do not decide survival of the marked swap, existence of an unlisted swap or exhaustiveness of the square. Can one separate the delayed phases by an invariant of the actual fixedness proofs that survives a move to another slot, without any bound on synchronizing their reducts?
