# A constant diagonal forces a unique return

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7854275561) · [First obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7854341373) · [Two controls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7854402015) · [Finite arity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7854475393) · [Review and checks](../reviews/switch-perturbation.md)

Use finite untyped λ-terms modulo pure β. Terms are closed except for indicated variables, and may diverge. All equations on inputs below are on **closed** inputs unless explicitly stated to be open. No η or ω-rule is used.

**Theorem.** Let m ≥ 1 and let D and P₁,…,Pₘ be closed programs. Suppose

    D(t,…,t) = b              for every closed t,
    P₁(b) = … = Pₘ(b) = c.

Then the operator

    T(x) = D(P₁(x),…,Pₘ(x))                                               (1)

has exactly **one periodic class**, b. A single instance T(a) = a already forces a = b. We require neither a test for equality nor any bound on the other ways of producing b.

This resolves the unguarded case of [Switching rows](switching-rows.md#3-finite-systems-with-arbitrary-controls). In the family there, if every cycle has two consecutive controls agreeing at the constant tuple, the only periodic class is that tuple. Otherwise there are countably infinitely many fixed classes. Section 4 states the test precisely. The negative half works for **every** common family of rows with the given square law.

These are ordinary proofs, with a focused Lean calculation for §§1–2. [Intrigila's problem](../research/problem.md) remains **open**. Section 5 gives a restriction on general finite examples.

## 1. A binary calculation

First suppose

    N(t,t) = b            for every closed t,              N(a,b) = a.    (2)

We show a = b. Set h(x) = N(a,x). Then h exchanges a and b. Put

    W(x,t,y) = N(h(h(x)), N(h(y),h(t))).

We have W(a,t,t) = a and W(t,t,b) = b for every closed t. In particular two equal arguments in the second equation suffice even when the program h is unknown elsewhere.

Here is a direct calculation with these two laws. It is related to the [Plotkin–Simpson argument in Selinger, Theorem 3.7](https://www.mathstat.dal.ca/~selinger/papers/cmaa.pdf#page=8). Take an ordinary closed fixed point combinator Y, so Y f = f(Y f). Write

    Z(t,s) = Y(λz.W(a,t,W(z,s,b))).

Take t solving t = W(Z(t,b),b,b) and independently s solving s = Z(a,s). Both equations have closed solutions by self-application. Set p = Z(t,b) and q = Z(a,s). Then

    p = W(a,t,W(p,b,b)) = W(a,t,t) = a,                t = W(a,b,b) = a,
    q = W(a,a,W(s,s,b)) = W(a,a,b) = b,                s = b.

Consequently a = p = Z(a,b) = q = b. No pointwise hypothesis was used to rewrite under a binder with a variable input. Only the closed equalities t = a and s = b are substituted in the two parameters of Z.

## 2. Two different controls

Suppose D(t,t) = b for all t, P(b) = Q(b) = c and D(P(a),Q(a)) = a. The difficulty is that P(a),Q(a) may come from two quite different computations that agree at b. It suffices to find **one** closed M with

    M(x,y,c,c) = P(D(x,y)),             M(c,c,x,y) = Q(D(x,y)).            (3)

Indeed write

    L(x,y) = M(P(x),Q(x),P(y),Q(y)),
    N(x,y) = D(L(x,y),L(y,x)).

Then L(a,b) = P(a), L(b,a) = Q(a), so N(a,b) = a. The two arguments of D agree at (t,t) regardless of M elsewhere. Equation (2) now gives a = b.

**Why (3) holds.** Use the [waiting terms with clean stages](binder-return.md#a-waiting-program-with-a-specified-failure-path) of [Diagonal chains §2](diagonal-chains.md#2-disjoint-waits). Two programs u,v share one search. They know their own finite texts by numerical recursion. Search for M and proofs at **free** x,y of

    M(x,y,v,v) = P(D(x,y)),             M(u,u,x,y) = Q(D(x,y)).

On a hit both programs return c. Also search for a proof u = v. If it wins, return different normal numerals, which is impossible by confluence. Use a fixed first-event rule. All searches are for finite syntax and β proofs.

If the programs were to wait forever, they would be inequivalent zeros, terms with no abstraction reduct. Each has cofinal reducts containing no proper closed zero. The diagonal equations give

    P(D(u,u)) = c = Q(D(v,v)).

Take a common reduct, tracking just the two indicated u occurrences in one history and the two v occurrences in the other. Give each of the four occurrences its own name. Copies keep that name. None can supply a binder. Within one history the surviving marks are disjoint. Across histories coincidence would identify u,v. To remove strict nesting advance the outermost marks to the clean stages, keeping track on both sides. An inner survivor would be a proper closed zero. The remaining marks are disjoint.

Replace the four groups by four independent variables and abstract them. This gives the searched M. On restoring the v groups specialize and advance them to their actual reducts, and replay the u history with the two original u occurrences replaced independently, skipping the interior steps of those marks. This proves the first open equation. Restore u instead for the other. The argument permits empty groups, duplication and work under binders. Other occurrences of the texts, for instance in P or Q, were never marked. We have contradicted permanent waiting. The successful return gives (3).

Only this existence argument for M needs the open tests. In the calculation after (3) closed instances suffice.

## 3. Simultaneous tests

Write P(x) for the list P₁(x),…,Pₘ(x), spliced into argument lists, and c̲ for m copies of c. For m = 1 the result is immediate. For general m take m groups of m arguments. There exists a closed M with

    M(c̲,…,c̲, X, c̲,…,c̲) = Pᵢ(D(X))                                         (4)

for an m-tuple X in group i, simultaneously for every i. Use m waits, one per group. In the search put the j-th wait in every position of group j whenever that group is held fixed. Test also for any two waits agreeing and prescribe distinct numerals on that event. The intended hit makes them all return c.

In permanent waiting the m expressions with all arguments of D in expression i set to wait i agree at c. Use a single common reduct by confluence for the finite family. Track the m designated occurrences of that wait independently. As in §2, advance the outermost marks to remove strict nesting. Coincidence across different groups is impossible. Restoring every group except i and replaying just history i gives the i-th open test. Thus the search succeeds, proving (4).

For each i set Lᵢ(x,y) to M with group i receiving P(x) and all others P(y). At (a,b) this gives Pᵢ(a) if T(a) = a. At (t,t) all the Lᵢ agree. Hence N(x,y) = D(L₁(x,y),…,Lₘ(x,y)) satisfies (2), proving uniqueness. We have T(b) = b. For d ≥ 1 precompose every Pᵢ with Tᵈ⁻¹. The hypotheses persist and the resulting operator is Tᵈ. This proves the theorem on all periods.

One can require the inputs of D to agree **within** each of finitely many specified groups, with different groups taking unrelated values. Require the corresponding agreements among the controls at b. To see this, pad each group to the greatest group size by repeating its first control. Pack one entry from each group into a Church tuple for each column. Let the new D project the needed entries from its columns. On identical columns each original group is constant, even for arbitrary supplied terms in place of well-formed tuples. The columns agree at b, and the original T is recovered.

## 4. All cycles of the switching system

Let J be a closed program satisfying

    J(t,J(t,x)) = k                                                       (5)

for all t,x and a common k. Then J(t,k) = k by computing its third iterate two ways. Choose a nonempty finite set of vertices, one successor s(i) for each vertex, and arbitrary closed controls Hᵢ on the entire tuple. Use

    T(X)ᵢ = J(Hᵢ(X), Xₛ₍ᵢ₎),           K = (k,…,k).

Use a Church tuple for the output and projections of any input. Thus every periodic input is a tuple up to β. K is fixed.

**Test.** If every directed cycle has an edge i to j = s(i) with Hᵢ(K) = Hⱼ(K), then K is the only periodic class.

For a fixed tuple X choose one such edge on each cycle. Pack the controls at the first ends into one program P and the controls at the second ends into Q, in the same cycle order. Then P(K) = Q(K). We construct D(p,q) using the particular closed tuple X. At the chosen edge on cycle l start with

    J(pₗ, J(qₗ, Xₛ₍ⱼ₎)).

For every output coordinate follow successors to the first **start** of a chosen edge, allowing distance zero. Prefix the displayed expression by the rows J(Hᵥ(X),−) along this path in their order from that coordinate. Use the corresponding projections of p,q. No symbolic equation remains to solve, since every vertex reaches a chosen start. At p = q all the outputs are k by (5) and absorption. At P(X),Q(X) the two rows and all prefixes return the desired coordinates by the actual fixed equations. Thus D(t,t) = K and D(P(X),Q(X)) = X. Section 2 gives X = K. We do not claim T = D(P,Q) off the chosen solution.

For a return of length d, take the d phase tuples Xʳ = Tʳ(X) with r modulo d. On the expanded vertices (i,r) the successor is (s(i),r−1), and the control is Hᵢ on phase r−1. This is again a fixed system of the same form. Every expanded cycle projects to a whole original cycle, possibly traversed more than once. At the constant expanded tuple the required edge still occurs. Hence every phase is K.

For the [particular printed family](switching-rows.md#2-one-family-on-all-modes) the converse is the [positive test](switching-rows.md#4-why-arbitrary-labels-survive). If some cycle has unequal consecutive controls everywhere at K, there are injections of all closed classes into disjoint cycles of every prescribed least length, including one. That proof uses the construction of the family and its strict comparison, not just (5). This settles the unguarded alternative left there. The separate two-map encoding of an arbitrary operator in [Switching rows §1](switching-rows.md#1-preserving-everything-on-one-product) lacks the common family with the required controls.

## 5. What survives for arbitrary operators?

Here is an independent way to get the interpolation used at (3)–(4) in a hypothetical finite fixed set. Its hypotheses concern the **outputs of arbitrary observations** at certain fixed points. They need not themselves be fixed.

Let F have finitely many closed fixed classes. There exists a fixed class b such that for each finite list of closed observations P₁,…,Pₘ with Pᵢ(b) all equal there are a closed m-ary L and an integer n ≥ 1 satisfying

    L(b,…,b,z,b,…,b) = Pᵢ(Fⁿ z)                                         (6)

at position i, even at a **free** z. We can use any larger n by precomposition since F(b) = b. In particular these axes realize Pᵢ on every fixed point. The same b works for all lists and all arities.

Use the normal seeds in [Paired inputs §1](paired-inputs.md#1-keeping-the-input-free). Briefly take a normal code Q, J₀ = λa b.a b, with Q J₀ reducing to F. One such Q abstracts the guard variable replacing each application M N by j M′ N′ recursively. Put R = λs q.q J₀ s. At distinct closed normal tags t take

    Vₜ = λv p f.f (v v t R Q),      Zₜ = Vₜ Vₜ,      Sₜ = Zₜ t R Q.

Each Sₜ is fixed, even for arbitrary closed tags. For this Q all tags therefore give a common b by the finite range theorem. Indeed the finitely many inverse images of the possible values are c.e. and β-invariant. If each missed a term, a wait could return such a missed term for the first class certified at its own text, as in [Tree presentation §1](tree-presentation.md#1-two-readings-at-one-argument). For the argument it suffices that some b occurs at infinitely many normal tags. Use m different ones there and join the m terms Pᵢ(Sₜᵢ) at one endpoint. Follow the indicated seed of each history. Its only own step replaces it by λp f.f Sₜ, with the successor seed one generation later. Other steps copy or erase marked seeds by substitution, or occur away from them. No uncontracted seed supplies a binder. Distinct terminal groups cannot intersect, since their normal halves have distinct tags and contain no seed.

Take n larger than all generations used, with initial generation zero. At each remaining generation j of history i put

    λp f.f (Fⁿ⁻ʲ⁻¹ zᵢ).

This replacement respects the seed step by β, since the next replacement supplied t,R,Q gives Fⁿ⁻ʲ⁻¹ zᵢ. It respects ordinary steps by substitution. In a group filled at b the replacement is equal to the original seed by its unfolding. Thus filling all other groups at b restores their values while replaying history i gives (6). Fresh names keep the zᵢ free until abstraction. This is the same seed mechanism as [C012](../research/claims/C012.md), with different exterior observations and a shared endpoint.

**A consequence for pairs.** Let a be any fixed point. For all P,Q with P(b) = Q(b) one closed L satisfies L(a,b) = P(a), L(b,a) = Q(a). If there is a closed h exchanging a,b, then

    {(U a, U b) | U closed} = Θ(a,b),

the least equivalence compatible with application identifying them. The displayed set is reflexive and compatible, symmetric by h, and transitive as follows. Given U b = V a, use (6) with P = U and Q = V ∘ h. Then z ↦ L(z,h z) takes a to U a and b to V b. Inclusion in the generated theory holds by congruence.

If different choices of closed normal Q with Q J₀ = F give two different centres a,b, they too would give transitivity in the indicated direction without assuming a swap. Indeed for U b = V a take a tag at b in U and a different tag at a in V, each with its own Q. The seeds still cannot intersect because the tags differ and all halves are normal. The same proof gives L(z,a) = U(Fⁿ z) and L(b,z) = V(Fⁿ z). Use L(z,z) on a,b. We make no assumption that arbitrary fixed points occur at these tags.

**Limit.** In (6) the common value at b is essential. For the switching family the two successive rows in (5) supply a program with a constant diagonal. For general F, (6) supplies the two opposite readings but gives no such program returning a at their outputs. The remaining question is whether finite exhaustion forces a way to recover a from those two readings while sending their diagonal to b, or rules such an argument out by another mechanism.
