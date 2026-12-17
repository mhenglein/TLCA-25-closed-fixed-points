# Free substitutions and the next family of fixed terms

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7810384415) · [First comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7810541960) · [Review](../reviews/free-substitutions.md)

The [previous obstruction](fresh-guards.md) left two questions. Can repeated use of a single link in that example help to merge the protected solution with the default? Does permitting arbitrary finite substitutions separately at **every** repetition remove the obstruction to coverage?

Here are the main results for the two-list construction in pure λβ, including nonnormal inputs.

* There is no saving at the protected point from any of the repeated substitutions of that link specified below. The estimate loses **zero** per layer. It works even when the terms threaded through the lists vary and there are infinitely many different ones.
* Even allowing arbitrary finite ranks anew at each site in each repetition, the restricted printer still has a closed injection of **all** closed β-classes into the fixed classes. We drop the subsequence requirement of [Fresh guards §4](fresh-guards.md#4-the-count-and-the-cost-on-every-representative) entirely. The same holds with any common rank bound ωᵐ for finite m. Each additional controller can use the preceding one as its update.
* In the unrestricted construction we compute the **exact** first rank at which each finite tree of these links becomes free. A level m > 0 adds ωᵐ+1 to the rank of its argument. Separate slots in one prefix take the maximum. Thus the whole construction in this note can be accommodated below ω^ω, allowing the finite levels to be unbounded between trials.

The conclusion about the restricted printer does not settle the count for the unrestricted one. [TLCA 25](../research/problem.md) remains open.

## 1. Measuring at the first pair

Use the installed lists of [Fresh guards §1](fresh-guards.md#1-operators-and-prices), with the spine numeral in G and with the **two** literal protected wrappers of [Paired readings §3](paired-readings.md#3-applying-the-test-to-the-two-lists). Keep the Ω fillers of Fresh guards. Use the negative test only in J as in [Key projection §4](key-projection.md#4-uniform-bound-on-the-projected-return). We recall the conventions.

    Ω = (λv.v v)(λv.v v),       I = λv.v,       K = λu v.u,
    ⟨l,r⟩ = λs.s l r,            B = G[Ω],       F[x] = ⟨G[x],J_B[x]⟩.

Write = for β-equivalence, →* for reduction and brackets for literal insertion. Each field contains an ordered forest under a binder a, with a wrapper a x for the old input. A front expansion writes the front print in place of the old payload and moves the old one into a new first child. A back expansion adds a last child with the back print. These are the completed generator blocks with indices normalized. Exterior expansion does no work inside old payloads, threads or new prints. In J the thread B is passed as a parameter by both generators and written bare as the first field of every new print, a pair. Allow other closed threads y in J_y too. All raw G backs and invalid fronts release Ω. The remaining fronts release the special pair with first key B or a closed negative trial x. The literal release at index k is behind k+1 successive I I steps with last operand K. Use simultaneous recursion on program indices and arbitrary computable padding as in [Key feedback §§1–3](key-feedback.md#1-the-two-lists-and-the-upper-bound).

At a link between x and Ω we have G[x] = B. Take identical front expansions until the address of the link, following the moved old input. There expand the front on the Ω side, the back on the x side. The two payload comparisons are the raw front against x and Ω against the raw back. J links all solutions of v = ⟨B,J_B[v]⟩ to one such S by positive certificates. The special G release is ⟨B,J_B[S]⟩, so S is fixed. For the protected point P use the first pair reached by the call R in Paired readings,

    R →* P →* ⟨A*,J*⟩,       A* →* G[R],       J* →* J_B[R].

Already at this first pair each field is I (λa.m(I) a (a R)) for its corresponding code m. The literal a R is present **before** installation. Thus P too is fixed. They coincide iff A* = B. With unrestricted negatives every fixed term different from P supplies a trial and hence equals S, by the [upper bound](key-feedback.md#1-the-two-lists-and-the-upper-bound). The argument uses only the fixedness equation, the J field and genuine forward searches to the protected P. The symmetric choice of code preserves the gate calculation and the validity of the searches.

Use the [directed price](stored-keys.md#1-the-price-and-a-serial-test) d. Charge one for a parallel β round if at least one selected redex has abstraction and operand simultaneously β-equal to I under some closing substitution. Other rounds are free. Minimize total charge on the first term's path to a common reduct, allowing infinity. Projecting a schedule across forward reductions cannot increase the charge, by residual stability and parallel substitution. Thus advancing the first term preserves upper bounds and d satisfies the triangle inequality. Exterior expansions are free.

Set h = d(B,A*). Then

    h = d(B,G[R]) = min { d(v,R) | v a raw G front }.                   (1)

In fact for any raw front v the exact orientation above gives d(B,G[R]) ≤ d(v,R), using the join with R in place of literal release and decoding the back on the uncharged side. And d(B,A*) ≤ d(B,G[R]). For the converse finish any priced join from B with A* by the [scheduled waves](fresh-guards.md#reading-joins) from B. In each free round develop the old free redexes, in a paid round all old redexes. Complete the generator blocks, leaving the new prints raw until the next wave. The chosen developments extend the scheduled ones. Project the remaining schedule after each extension. Thus any final payload descending from a print has used at most the starting budget from its raw spelling.

The opposite reading must put a reduct of R in a whole slot. Indeed mark a R at the first pair. Its head stays free in the body. Erasing all copies would allow the same reductions with a fresh variable in place of R, impossible by confluence with the installed field and persistence of the old input in cofinal expansions there. A surviving occurrence cannot be inside closed payloads. It cannot be inside normal generators or indices either since R cannot normalize, by its reduction to a pair with a list field. The remaining positions with this head are whole wrappers. The same argument works for J*, with the additional thread positions closed. This is the unlabelled part of the [protected route proof](key-feedback.md#4-routes-under-a-directed-bound). Since Ω and every raw back cannot meet R, the matching payload from B descends from a front. This proves (1).

Consequently in **any** finished expansion of B with selected raw payloads replaced by closed q, even without β-equality to the originals, the resulting key c satisfies

    d(c,A*) ≥ min({h} ∪ {d(q,R) | q a replacement}).                     (2)

Indeed a new raw front also costs at least h. The estimate also applies to G[q] in place of B with the old Ω changed to q. For a pair ⟨c,r⟩ we have d(⟨c,r⟩,R) ≥ d(c,A*) by exact head factorization on R. In particular the special front after release costs at least h. All statements include the case h infinite.

## 2. No loss on a changing controller

Take a finite or infinite system of closed terms X with the following literal openings at the first binder on their deterministic weak head paths, with Y the specified successor in the system.

    X →* ⟨L,J_y[Y]⟩.

Here L is arbitrary. Require that no application reduct of X can be an application reduct of R. It suffices throughout to have a final operand Ω t until the binder, including after factoring through any weak head stop. For R the last operand is E or a reduct of R at those stops, by the [gate calculation](stored-keys.md#1-the-price-and-a-serial-test). Both have a binder reduct. We claim

    d(X,R) ≥ inf { d(y,A*) | y a thread on the successive openings }.    (3)

**Proof.** Otherwise choose a violating join with smallest endpoint among all starting terms of this system. The endpoint is a pair. On both paths move the head steps first, reaching the indicated pairs and then reducing their fields. This preserves the charged bound on the X suffix. Until a required head contraction occurs the chosen steps are internal to its parts or to other operands. Replay them by substitution, still in the same parallel rounds, omitting the coincidence. Any residual of a free redex is free. Repeat up to the forced pair, as in [Paired readings §2](paired-readings.md#2-prices-for-genuine-β-paths).

Complete the J field by the scheduled waves from the X pair, with a common continuation of the endpoint. Read the old a R of J* in the resulting field. At a new slot the first key comes from y within the same budget, including any work done in the parameter before the print. Strip the two pairs there. This gives the excluded bound on d(y,A*).

Otherwise the old a Y and a surviving a R agree already in a proper subterm of the **original** endpoint. Indeed both travel whole with internal reductions only. On the X side the installed old wrapper persists even in unfinished blocks, by [Growing inputs §2](growing-inputs.md#2-size-and-cancellation). On the R side trace the final marked copy back through the same continuation. The free head has a unique source node in the endpoint, so both readings there use the same wrapper and operand. Prefixes outside the wrapper cannot alter the closed inputs. Restricting the charged suffix gives at most its original price, since the wrapper is never supplied and a closed payload receives at most one internal round per round. This gives a smaller violating join from Y, impossible. No finiteness of the set of threads is used.

Thus any finite number of operations (2) and (3) starting with keys of price ≥ h again gives keys of price ≥ h.

**Simultaneous version.** Suppose each key in a set is B or a finished expansion as in (2) with replacements among controllers as in (3), and all their threads are keys from the set. All these keys and controllers have their respective prices ≥ h. We allow circular dependencies.

Minimize endpoint size jointly for failures on keys and controllers. At a key with price below h the completed reading must match a changed controller. That comparison occurs in the original endpoint by the same trace back of the two whole wrappers. At a controller we have already handled an old match. A new match must now give a smaller endpoint for a key. Trace the selected a R′ back from the completion to the endpoint in the J field. The application a R′ with a possibly earlier R′ already exists there, since the marked wrapper travels whole. In a reduct of installed J_y[Y] every such free a comes either with the old input or with a printed pair. In fact the occurrences of a in the two generators are all in applications a ⟨c,code(t)⟩. The argument remains a pair while those occurrences survive. Its first field c is the thread variable of the block. The only substitutions there are other thread variables or copies of y with internal reductions. This follows by the arities and order of the generator calls, which pass the same thread to every stage and terminal and use separate argument positions for boxes and tails. Equivalently add a thread sort, passed as a variable or a copy of the initial thread, to the [exterior syntax check](paired-readings.md#2-prices-for-genuine-β-paths) in J. Reductions under pending binders do not turn a thread variable into a computed application.

The old wrapper cannot give the new match since its unique surviving copy is elsewhere. An unresolved thread variable cannot be the first field of this closed R′. Thus a reduct of y is already the first field at the original endpoint. Its path from y costs at most the scheduled price by restriction through the copies, which move as units in the thread positions. Each parallel round develops old redexes inside first, so copying the result and passing it onwards in that same round cannot give a second internal round. We have a strictly smaller comparison of y with A*, as required.

## 3. What happens to one link in the residual squares

Write a driver with thread y, update Φ and tag t by taking

    D = λd y z.⟨G[d d y z], J_y[d d Φ[y] z]⟩,        X(y,t) = D D y (Ω t).

This is literal insertion, so Φ[y] in this definition is the actual template, with no call by name to a separately applied operator. For a finite vector of registers take one operand per register, substitute the tuple of templates simultaneously and use a specified register as thread. This convention will also apply in §§4–5. Each is a controller of (3). If the thread at the initial vector is β-equal to B and the next vector equals the initial one componentwise, the initial value is fixed by congruence. The same applies to every subsequent vector.

Use Q(y,u) for the identity update, one register. Fix a link at k releasing Q(B,u) against Ω, and put H[y] = G[Q(y,u)]. All tags u can supply such links in the unrestricted version. The literal opening and the empty right path suffice in the [negative trial](fresh-guards.md#6-the-unrestricted-printer-can-pay-at-every-level), since a pending last operand Ω u excludes the protected redex. Choose the following **single** template M[y].

* At the k ancestors keep the identical raw front on both sides and follow the moved old input.
* At the link write Q(y,u) in front and Ω in the child, with the remaining forest syntax from the link comparison of §1.

Then δ takes B to M[B] by the front steps including literal release, and γ takes H[y] to M[y] by the shared ancestors and a back step with decoding to Ω. The latter path does nothing inside the one y in Q. All other positions, even those with earlier raw prints, agree literally at the chosen normal indices. Thus

    B →* Mⁿ[B] ←* Hⁿ[B]

by n nested copies of δ on the left and n copies of γ on the right. The right path is uniform with the bottom B replaced by a free variable. For any word of such links the same description works with the specified tags and addresses in order from the outside in.

Fix L ≥ 1. Use the driver Z(y,t) with update Hᴸ, taking y initially B. For the comparison at x = Z(B,t), let δ_L,γ_L be the just specified paths with n = L. Take b to perform δ_L in the register of x. For a expose the pair and perform γ_L in the updated register in the old J child. Thus the common child is Z(Mᴸ[B],t). In the [projected comparisons](key-projection.md#1-reductions-to-keep) set

    e₀ = identity,      eⱼ₊₁ = b followed by eⱼ/a restricted to that child.

Here / takes only the opposite residuals. If eⱼ acts by πⱼ in the register of x, then πⱼ₊₁ is δ_L followed by Hᴸ[πⱼ]/γ_L, since the opening copies the register into all its uses. The restriction is exactly Mᴸ[πⱼ], by the uniform single occurrence just checked. Thus after eⱼ the register is literally M^{Lj}[B], including the case j = 0. The J exterior after eⱼ/a can be taken as the initial installed one with this same thread in all positions. Any additional exterior expansions also use that thread in the new pairs.

By (2)–(3), **every** word in H and M applied to B has price at least h against A*. This also bounds the prices of Q on these arguments against R, and of Z on M^{Lj}[B] against R since its successive arguments use Hᴸ. Thus the actual comparison giving arbitrarily large cost from B in [Fresh guards §6](fresh-guards.md#6-the-unrestricted-printer-can-pay-at-every-level) cannot itself give any saving on h. This concerns these particular paths. It does not license subsequent arbitrary internal reductions of the thread.

More generally a trial at k can use every site key of the simultaneous version of §2 at any repetition, or any c with d(y,c) ≤ k from such a key y. In that case d(c,A*) ≥ h−k when h is finite. Indeed in a collapse the raw minimum (1) supplies a trial with d(x,R) ≤ h−k−1 by removing the serial guard as in [Stored keys §1](stored-keys.md#1-the-price-and-a-serial-test). The special pair cannot provide it. At a trial with this site condition, projecting a comparison over the split and restricting at an auxiliary would give d(c,A*) ≤ h−k−1 by stripping the new pair, which is impossible. The [route iteration](key-projection.md#4-uniform-bound-on-the-projected-return) then forces agreement at every length and the finite root test contradicts acceptance. This last implication uses the histories and cut from that argument. A bound at the sites sufficient for the mathematics does not automatically give a finite test in the syntax of the printer.

## 4. Prices with unbounded finite replacements

Here is a different test for coverage. Keep the initial bound of [Fresh guards §2](fresh-guards.md#2-the-mandatory-cost-of-one-more-layer). Every ordinary trial x released at k must exhibit a reduction to a pair with a finished J and outer stage thread c satisfying d(B,c) ≤ k. The term c may be a reduct of B. This bound is available by finite padding on a supplied path in the unrestricted printer.

Use the [replacement rule](fresh-guards.md#3-repeating-a-fixedness-comparison) with its actual projections. Briefly, a comparison of q consists of a : q →* T(U) and b : q →* U. Here T is a pair with finished J, selected payload U and pairs exposed in every other slot. Its sites are the threads of all stages and terminals and the first fields of those other pairs. Use the eⱼ of §3. For each j ≥ 0 complete eⱼ/a in J, keeping its exact endpoint in the chosen old payload. Use the sites of these specified completions, including new prints, all closed. The paths are as in the cited rule. In particular the initial comparison and its repeated projections are those of the **same** q.

For ordinals α define C_α on closed terms by

* C₀(V) = d(B,V).
* C_{α+1}(V) is the minimum of C_α(V) and every g+d(c,V) as follows. Use a nonnegative integer g and an exterior expansion of B for c, replacing any raw prints with closed q having comparisons as above whose sites w all have C_α(w) ≤ g at every repetition. Different q may use different comparisons. Leave the old Ω unchanged.
* At a nonzero limit λ take the infimum of the preceding prices.

These are mathematical tests. No effective decision procedure for a transfinite condition is needed. The values are natural numbers or infinity. They decrease weakly in α, with

    C_α(V) ≤ C_α(W) + d(W,V).

Use the triangle inequality at the base and at each new starting key, then take infima. In particular C_ω permits a **new finite rank at each use**. The uniformity in the successor rule is only inside that particular choice of c and g. The hypothesis on trials in §6 will allow growth with the repetition number.

For any driver X(y,t) of §3 with thread y and any closed update Φ, denote G[X(y,t)] by D(y). The update need not fix B for the following estimates. Then

    C₀(D(y)) ≥ 1+C₀(y).                                                (4)

Indeed at finite minimum read the old X in G as in (1). A matching raw front must pay k+1 before release. It cannot meet X with last operand K, by the pending Ω t. After that guard advance to the literal output. The special pair would compare B with D(y) at strictly lower price by first projection. At a trial use its initial bound and strip the J outer thread, which must meet y. This proves (4) by the triangle inequality, exactly as in [Fresh guards](fresh-guards.md#2-the-mandatory-cost-of-one-more-layer).

For a new alternative g+d(c,D(y)) at rank α+1, suppose n = d(c,D(y)) is finite and below C₀(D(y)). At a finished join the old X must then meet a replacement q within n. A raw match would compare B to D(y) at the same cost by the exact link orientation. Starting with this comparison, at each repetition j reached along the selected children we have

    C_α(Φʲ[y]) ≤ g+n.                                                   (5)

Either this continues for every j or at some reached j we have

    C_α(D(Φʲ⁺¹[y])) ≤ g+n.                                               (6)

For clarity, a witness after eⱼ reaches a reduct of X(Φʲ[y],t) at extra cost ≤ n. Project over a, complete eⱼ/a as specified, and project the suffix over that completion. Finish the suffix by the waves of §1. The root thread comparison gives (5). The other arm's old successor in J either meets an auxiliary pair, giving (6) by its first field, or it meets the selected child. In the latter case restricting to that occurrence and prepending b gives the very next witness by the definition of eⱼ₊₁. Thus the price n is kept at each repetition regardless of the cost of b. This argument needs neither fixedness of q nor a negative certificate for it.

It follows already that

    C_{α+1}(D(y)) ≥ C_α(y).                                              (7)

For the new alternatives use (5) at j = 0 or (4). The inherited C_α(D(y)) also suffices, by induction from (4), using monotonicity at successors and the infimum at limits.

## 5. Moving through a whole block of ranks

[First escape](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7810655896) · [Simpler iteration](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7810801361)

Form the following unary templates. At each new level use any closed tag, fixed throughout the repetitions of that level.

    X₀(y) = Q(y,t₀),          Φ₀[y] = G[X₀(y)],
    Xₘ₊₁(y)  opens to  ⟨G[Xₘ₊₁(y)],J_y[Xₘ₊₁(Φₘ[y])]⟩,
    Φₘ₊₁[y] = G[Xₘ₊₁(y)].

These are finite terms by §3. For every ordinal β and finite m,

    C_{β+ωᵐ}(Φₘ[y]) ≥ C_β(y).                                           (8)

At β = 0 and m positive the right side can be increased by one. We use ordinary ordinal addition on the right of the starting rank.

**Proof.** At m = 0 use (7). Suppose (8) at m. Put wᵢ = Φₘⁱ[y]. For all i ≥ 0 and all α ≤ β+ω^{m+1} prove

    C_α(Φₘ₊₁[wᵢ]) ≥ C_β(y)

by induction on α simultaneously for all i. At zero (4) gives at least 1+C₀(y). At a successor consider the new alternatives in §4, as all earlier prices already suffice. Write α = γ+1. A departure (6) gives the result by induction at γ and i+j+1. If we stay on the old child, (5) gives a bound from below by C_γ(wᵢ₊ⱼ) at every j. Choose j with

    β+ωᵐ·(i+j) ≥ γ,

possible since γ < β+ω^{m+1}. By monotonicity and i+j applications of (8) at m we are done. Infima give the limit steps. For β = 0 prove the stronger bound throughout. In the last inequality choose j sufficiently large with ωᵐ·(i+j−1) ≥ γ and i+j ≥ 1. Start the applications of (8) at w₁ instead of y. By (4) this gives the extra one. This proves (8), including its strict version.

In particular for every i ≥ 1,

    C_{ωᵐ·i}(Φₘⁱ[B]) ≥ 1             if m ≥ 1,
    C_{ωᵐ}(Φₘⁱ[B])   ≥ i−1           for every m.                       (9)

For the first use (8) i−1 times then its strict version. For the second use (8) once then (4) i−1 times. These bounds use no hypothesis on any of the tags succeeding at a link. If there is no join they still hold.

## 6. The fixed count under a common bound

**Theorem.** Suppose the initial bound of §4 holds. Let m and b₀ be fixed nonnegative integers. For every ordinary G trial x at k suppose there is a comparison of §4 with

    C_{ωᵐ}(c) ≤ k+b₀j

at every site c of the specified completion at every repetition j. Then there is a closed injection of all closed β-classes into the fixed classes of F. In particular there are countably infinitely many such classes.

For m = 1 this allows arbitrary finite ranks, even if they grow faster than **any** function of j fixed in advance. At each site a finite upper bound on the infimum is witnessed in the natural numbers. For larger m the same holds with ranks below ωᵐ. There is no restriction on how many different keys the repetitions can use.

**Proof.** First take X₀(B) at all tags. These are fixed. When some tag gives Φ₀[B] = B, choose one. This makes the update of X₁ at B equal to B, so every X₁(B) is fixed. Continue to m. At any stage with no such tag, all those tagged fixed points give the injection, as explained below. Otherwise choose tags through m. Write

    L = b₀+1,           wᵢ = Φₘ^{Li}[B].

All wᵢ are β-equal to B. Use a last driver Z at any tag t with update Φₘᴸ and let Zᵢ = Z(wᵢ,t), Vᵢ = G[Zᵢ]. Each Zᵢ is fixed and they are convertible for this tag. Suppose V₀ = B. Then all d(B,Vᵢ) are finite and by (4) at least 1+Li. Put

    p = minᵢ (d(B,Vᵢ) − Li).

We claim C_α(Vᵢ) ≥ p+Li for every i and α ≤ ωᵐ. At zero this holds by definition. At successors a new alternative below this bound would force (5)–(6). A departure is impossible by induction at the next index i+j+1 and preceding rank. Staying forever requires an upper bound on the prices of wᵢ₊ⱼ at the preceding rank independent of j. By (9) they are at least L(i+j)−1 for positive i+j. Take infima at limits. This proves the claim.

Choose i attaining p. Extract a trial at k meeting Zᵢ within cost n with k+1+n ≤ p+Li as in (4). The special pair again cannot do this. Use the chosen comparison of that trial. The same projection as in (5)–(6) now gives the upper bound k+b₀j+n at repetition j and rank ωᵐ. A departure would give

    p+L(i+j+1) ≤ k+b₀j+n ≤ p+Li−1+b₀j,

impossible. Otherwise L(i+j)−1 ≤ p+Li−1+b₀j for all sufficiently large j, also impossible. Thus V₀ differs from B for every tag.

In each exit case we have a closed family t ↦ Y(t) of fixed terms with G[Y(t)] different from B and first field literally G[Y(t)]. Thus no Y(t) equals a print of G or Ω. At a smallest join of two such terms, an application endpoint gives agreement of the tags by cancellation of Ω. At a pair endpoint complete the G fields. The two old inputs cannot meet any print. Hence the same old position already gives a smaller join inside the original endpoint, by the [wrapper argument](fresh-guards.md#4-the-count-and-the-cost-on-every-representative). This proves injectivity. The earlier finite list of chosen tags may be hardwired. No effective choice between the exit cases is asserted.

## 7. Exactly where these powers stop

[Calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7810958320). Use the unrestricted printer and the chosen tags through some finite level p. It has literal links at distinct addresses kᵢ for Xᵢ(B), 0 ≤ i ≤ p. Indeed the identity update starts the induction. Given the preceding link take the comparison of §3 with M and H there replaced by the preceding common spelling Mᵢ₋₁ and Φᵢ₋₁, with L = 1. The argument in §3 uses only the shared argument occurrence in the printed controller. The prescribed splits open the driver and act on the register in the selected child. The early descents encounter that same driver at arguments equal to B and may use the indicated register reductions as the residual suffix, as in [Fresh guards §6](fresh-guards.md#6-the-unrestricted-printer-can-pay-at-every-level). Every pending last operand Ω t excludes a root hit. This supplies the finite negative data and the new link after padding. Only the availability of one such address per level is needed.

### Trees of actual reductions

Expand B any finite number of times by fronts down the first child carrying its old Ω. Keep the front prints raw except that at some kᵢ we may perform a fixed decoding to Xᵢ(B), stopping at that literal spelling. In its register B repeat this instruction independently. Use only finite trees. Thus a node records a prefix length, and at each released address of that prefix a subtree giving the actual register. Set Mᵢ(c) to be the prefix through kᵢ inclusive with just that address released and register c. This is the link spelling of §3. Then

    B →* Mᵢ(B),                Φᵢ[y] →* Mᵢ(y),

the second uniformly leaving y alone. The register in Xᵢ(y) is a single operand.

Use the partial order of extending prefixes, releasing more addresses and extending subtrees. Two trees have a union ∨, given by the longer prefix, the union of the sets of releases and recursive union at common releases. The two paths to the union can be taken by **actual residual projection** from any common smaller tree. Here are the details.

* A front event expands the last stage once with the specified normalization. A release event decodes a specific raw payload by its prescribed path. Each is a whole finite block. The new subtree starts as the empty tree B.
* Distinct enabled events are disjoint. The next front acts below all previous front slots. An event inside a controller acts entirely inside its register. At the same event the two blocks are identical down to individual steps. Thus disjoint blocks project unchanged and identical blocks cancel, by the individual residual squares.
* Every event needed to reach a larger tree is forced by its prefix lengths and releases. Its prerequisites are the earlier fronts to that position and the releases giving its enclosing registers. Events only add data. Two orders of the same events differ by exchanges of adjacent incomparable events, which are disjoint. Equivalently project the first enabled block through the other path. Until it is taken there, all those blocks are disjoint from it. After coincidence its remaining projection is empty. If it is absent it survives unchanged. Repeat. This proves the assertion including paths that perform a long decoding before the other path begins.

For Xₘ(c) with m > 0 and c such a tree, put M = Mₘ₋₁. Reach r₁ = c ∨ M(c) from c by tree extension on b. On a open the controller and in its old J child take the uniform path Φₘ₋₁[c] →* M(c), then extend to r₁. The two arms have the same selected child Xₘ(r₁). Then the site keys at repetition j can be taken to be exactly

    r₀ = c,            rⱼ₊₁ = c ∨ M(rⱼ).                               (10)

Indeed assume eⱼ acts by extension πⱼ from c to rⱼ. On projection the uniform part carries πⱼ once, giving M(c) →* M(rⱼ). Its projection over M(c) →* r₁ gives the extension from r₁ to r₁ ∨ M(rⱼ), by the union calculation. Since rⱼ extends c this is rⱼ₊₁. Prepend b. The other copies in the installed J thread positions give rⱼ directly. For X₀(c) instead take b empty with the identity update. All sites then stay c.

### Least rank of zero price

Put μ₀ = 1 and μᵢ = ωⁱ+1 for i > 0. Give a tree with no releases weight zero. Otherwise give it the maximum, over the releases Xᵢ(y) in its outer prefix, of

    weight(y) + μᵢ.

This is ordinal addition **inside out**. Union takes the maximum of the two weights by recursion. In particular the order of nesting can matter. For example M₀(M₁(B)) has weight ω+2 while M₁(M₀(B)) has weight ω+1.

**Exact result.** The least α with C_α(c) = 0 is precisely the weight of c. The same formula applies to any finite word of Φᵢ and Mᵢ on B with the corresponding successive additions.

**Lower bound.** If a finished G field T contains an exposed Xᵢ(y) in a slot, then for every α,

    C_α(T) ≥ C_α(Φᵢ[y]).                                                 (11)

At a priced join from any starting key in the definition of C, read that slot. It must meet a raw front or a replacement. At a raw match the same comparison is available from B against Φᵢ[y] by the link orientation. At a replacement q, take the same q with its original site allowance as just one replacement at the front in a single front expansion of B. Against Φᵢ[y] take the back expansion and release the back to Ω at no cost on the charged side. Thus the same upper bound is available at that successor rank. These comparisons and taking infima prove (11), including the base and inherited options.

For any y with first zero rank ρ, the rank for Φᵢ[y] must be at least ρ+μᵢ. When i = 0 use (4) and (7), noting that a first zero never occurs at a nonzero limit. For i > 0 and ρ = 0 use strictness in (8). Otherwise ρ = γ+1. Then (8) gives positive price at γ+ωⁱ = ρ+ωⁱ. This proves the bound. If the first zero for y is not yet known to exist, the same lower argument works for any stipulated successor lower bound on it, using positivity below the bound. Induction with (11) now gives the stated lower bounds.

**Upper bound.** Induct on the weight. At zero use free exterior expansions. At a positive weight consider each release Xₘ(c) with child weight ρ. For m = 0 it can be used as a replacement at rank ρ+1 at zero cost by the identity comparison. For m > 0 the registers of (10) have weights at most

    ρ + μₘ₋₁·j < ρ + ωᵐ.

Indeed the recurrence takes the maximum of ρ and the previous weight plus μₘ₋₁. Thus all these registers have price zero at rank ρ+ωᵐ by induction. One more rank permits this replacement. The maximum is a successor. By monotonicity its predecessor suffices for the comparisons of all the finitely many releases. Replace all their slots in the original exterior expansion at once. This gives the desired price zero.

Finally a word with Φᵢ symbols reduces to the tree obtained by replacing each Φᵢ by Mᵢ using the uniform back paths. A zero comparison to the tree gives one at the same price to the word by this path on the uncharged side. The lower bound for the word used (8) directly at Φᵢ and (11) at Mᵢ. This proves the formula. In particular even arbitrarily long words over the chosen finite tower cost zero at rank ω^{p+1}.

### Limits

These same trees are harmless for the comparison to the protected point. Take all the trees and close also under forming keys with controller slots Xᵢ(y) of these levels and under Φᵢ. All successive threads of such a controller have the same form. Apply the simultaneous estimate of §2. There is no saving on h even though no common finite power of ω suffices to give all the trees zero price when one varies p.

The first attempted diagonal uses a register containing i and y and replaces them by i+1 and Φᵢ[y]. Each Φᵢ[B] equals B in the unrestricted construction. The obvious numerical register changes β-class, so the fixedness proof by congruence at the initial vector fails. Nor does collecting the pointwise proofs prove a β-equation under a binder on i. The next question is whether a **single** finite update preserving an initial closed register can force unbounded prices even at C_{ω^ω}, or whether every return of the unrestricted program can be certified by a well-founded substitution argument or the simultaneous test of §2. Projecting over an arbitrary split can enlarge a join, so the strict size argument in §2 does not apply to arbitrary cycles of such projections. The full count remains open.
