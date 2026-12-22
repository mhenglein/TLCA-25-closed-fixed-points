# What remains of nonterminal separation

This note uses [the inverse proof](inverse.md) §§1–4, in particular the first-hit times b_i and the exit permutation σ. Sections 1–3 concern the original certified installation. Section 4 explicitly specifies a separate paid variant before using it. The conclusions on the original first-hit bound and the directed two-row equations received an independent check. Section 4 remains a conditional calculation for review. Its use of the first comparison at U is an additional obligation. See the [verification record](inverse-checks.md).

## 1. Conditional form of the remaining collisions

For a collapsed i the names (i,p), b_i≤p≤h_i, all have actual value U. Call these the phases. Each has a preceding phase

    D(i,p) = (i,p−1)                 if p>b_i,
    D(i,b_i) = (σ(i),h_{σ(i)})       otherwise.

This is a permutation, since σ is one. On an orbit O of σ its cycle length is ∑_{i∈O}(h_i−b_i+1). The finite gap cutoffs in [inverse](inverse.md) §4 show that every such cycle is finite. A nonterminal collapse requires such a cycle of length greater than one. The converse about a particular cycle needs at least one b_i<h_i. A nontrivial σ orbit could also permute several terminal-only names.

In the actual fibre F^{-1}(U), the chain edges alone form a tree (as an indexed undirected graph, including possible parallel edges in the test for cycles). To verify this, delete U. A remaining component attached by a collapsed edge U → A_k contains exactly one sink t_i, by [inverse](inverse.md) §4. In a functional graph all vertices connected to a sink reach it, and there is no undirected cycle, including a parallel pair or a loop. A further incident edge pointing to U would require a vertex whose outgoing edge is missing after deletion, hence a second sink distinct from t_i. Two edges out of U into this component are excluded by uniqueness of the assigned exit. A component attached by an incoming edge B_j → U has B_j as a sink after deletion. A second such attachment is impossible by distinctness of the non-U terminals. There is no collapsed self-loop U → U since every collapsed edge is assigned. Connectivity to U is by the kernel, where all other links are loops at U. This proves the tree assertion.

Consequently any projected walk between the old child of a phase v and U enters U through one specified port. If p>b_i the old child already is the literal R(Dv). If p=b_i it follows the unique chain path from t_i to U and that path exits the last dash at the raw B_{σ(i)}, representing R(Dv). The chain part cannot backtrack, because there is one address per chain row and consecutive addresses differ. On reaching U the only possible further excursion returning to U is a call or certificate loop. Removing those loops leaves the unique simple path whenever the endpoints are distinct and the path passes through U. For two phase endpoints with distinct names the two old children, if both different from U, are distinct t_i, so their path also passes through U. The same description from the other end applies. A nonempty string of loops might leave the old children in the same actual class without a direct join of their spelled predecessors.

Two consequences that do not need any cost conjecture are as follows.

* If x_i=W_i, then b_i=h_i. The terminal collapses by the chain rule, but earlier collapse would make A_i=B_i=U, a forbidden collapsed self-loop. The edge out of U to t_i is i itself. The same conclusion holds when x_i is β-equal to W_i.
* If x_i is fixed, A_i=U and F B_i=U, but B_i≠U by the same self-loop exclusion. In this case b_i=h_i+1. More generally A_i=U suffices.

## 2. Why a blanket comparison charge is not a finite test

Take an allowed enumeration with x_i=W_i at arbitrarily large i and all texts enumerated on the remaining indices. For the **single** fixed text z=U with its fixed call proof, infinitely many different literal terminal descriptors R=B_i equal z. Nevertheless the two directed comparison costs d(R,F[R]) and d(F[R],R) are unbounded on these names. Here d is the minimum number of parallel rounds on the first input in a join with unrestricted other arm.

In fact every join of B_i=F[t_i] and F[B_i] gives a walk from t_i to U. Its chain path has to use the row i at its unique address j_i, by §1. Both raw arms of that dash take part in J comparisons, one on each side, against an old packet or another address. For each of these comparisons, normalizing all raw indices adds at most one round on a given side from the opposing source. The raw arm at j_i then needs at least j_i+3 rounds before the binder, by [D, lines 81–105](../fixed-endpoint.md#forcing-both-charged-prefixes). Each original budget is at least j_i+2. They are individually unbounded. The application F R in place of F[R] changes this bound by at most one, by the rectangle.

It follows that a demand to cover **all literal descriptors β-equal to a given certified z** by a single saving larger than both directions of R against F R is false already at U, if terminals are included. A finite price for z's own proof is of course possible. If infinitely many different rows ever have early hits, the same obstruction applies even on nonterminals. Take their first-hit R(i,b_i). The walk from its old child t_i to U must cross the distinct exit σ(i), with the same two directed lower bounds at that address. This is conditional on infinitely many early hits. A later projected J identifying R with z is not part of the proof supplied to the printer.

## 3. A two-row test for actual early collapse

Take x_0=W_1, x_1=W_0, with any allowed total enumeration following them. Put P=R(1,3), Q=R(1,4). This P is local to this example and is unrelated to the Meeting prefix endpoints. The **actual** chain laws give

    F² W_1=F³ W_0,   F⁴ W_0=F⁵ W_1,
    F[P]=Q,          F[Q]=P.

Thus P equals U exactly when these two phases meet. If they do, b_1=3. Indeed b_1≤2 would imply A_1=F² W_1=U as well as B_1=U, a forbidden collapsed self-loop. With b_1=3 we get b_0=4, σ(1)=1 and D interchanges P and Q.

These equations alone give no β proof of P=Q. Both alternatives occur in the following finite graph controls, which are **not λ models of the whole operator**. Start at the vertices W_0,a,B_0 and W_1,b,c,P,Q on two paths under F, with successive letters denoting the next value. Put F B_0=c, F Q=P, F U=U. Use links B_0 -- b, Q -- c. The kernel is exactly their equivalence closure, with one fixed U and a separate two-cycle. Now identify P and Q with U, leaving all other vertices distinct. The kernel is still exactly the indicated equivalence closure, with first hits 4 and 3. The gaps and barrier in [inverse](inverse.md) hold in both. The controls show the insufficiency of the kernel and counting argument for this last distinction. Neither is a counterexample to separation in the self-referential λ construction.

**All rows have a protected initial segment.** In any collapsed row i, all m=b_i+1,…,h_i require distinct indices j with h_j<m and b_j=m, by [inverse](inverse.md) §4. Each such j is uncollapsed and j<i. Thus

    h_i−b_i ≤ #{j<i : B_j≠U} ≤ i,             b_i ≥ i+2.

In particular every R(i,p) with p≤i+1 is different from U, with no restriction on x_i. Equality in the numerical bound is tested by a concrete family. For any prescribed m≥1 choose x_0=W_m and x_j=W_{j−1} for 1≤j≤m, completing the enumeration after m. Beginning with F^{2m+3}W_m, apply the chain laws in decreasing order j=m,…,0. Just before row j the exponent m+j+3 is at least h_j+1. Each use reduces the exponent by one and changes the base to x_j. Hence

    F^{2m+3}W_m=F^{m+2}W_m.

The m+1 written phases from m+2 to 2m+2 are either pairwise distinct in β, or all U by [inverse](inverse.md) §2 and the cycle equation. The latter case would attain b_m=m+2. No assertion that this alternative occurs in λβ follows from the family.

## 4. Conditional certificate costs for finite phase cycles

The general estimate below uses either the original constant saving s=20 on certificate links, or the following **separate paid variant**, specified before analysis. Construct that F from scratch, maintaining the chain, call and filler rules. For a valid certificate z=F z of m elementary β conversions set

    c=m+1,          s=s(c)=(c+3)².

Book s on both sides of that certificate link. The extra one accounts for passing from F z to the inlined F[z]. Its joint comparison with z costs at most c since each directed step supplies a join of price one, and composing joins by the parallel rectangle adds at most their totals. In particular s exceeds the proof length plus **both** directed costs for this very certified representative. One may also compute a least joint price by a finite search up to c. No use is made of a uniform bound for all its β spellings. The test verifies the finite supplied script and computes the two packet codes, b bounds and first passing padded address as in [inverse](inverse.md) §1. Every given test is total, independent of evaluating a self-referential print. Every valid certificate is printed. The full argument in [inverse](inverse.md) continues to hold in this installation, including the inverse obstruction. It uses precisely one fixed class, width one, divergent head, (735), (736) and onto for this F.

**Proposed necessary cost under the stated walk and projection assumptions.** Fix a D-cycle V of length N≥2 over an orbit O of σ. Write ℓ for the least sum of parallel budgets for one common reduct. Put

    μ = (∑_{i∈O} (20h_i+20)) / N  > 40.

Indeed N=∑(h_i−b_i+1)≤∑(i+1) by §3. There must be a printed certificate with text z for which the **least** joint price e=ℓ(z,F[z]) is at least μ. The claim concerns a certificate minimizing a comparison with V, not an arbitrary expensive spelling.

For v=(i,p) in V write v also for its literal descriptor. Put g(v)=0 when p>b_i, and g(v)=20h_{σ(i)}+20 when p=b_i. By §1, g is exactly the booked charge on the phase side of the J at U, where the predecessor Dv appears. Set a rational potential φ on V by

    φ(v)−φ(Dv)+g(v)=μ,             min φ=0.

This is consistent around the cycle by the definition of μ. For each phase-side comparison the change of potential plus the booked deduction therefore saves μ. The calculation is local to the J at U, where the opposing input is old or a raw input at a different address. Minimize over v in V the following quantities, allowing all calls and all valid certificates of this operator.

    ℓ(v,S(t)) + φ(v),
    ℓ(v,z)    + φ(v) + s.                                             (5)

Write M for the minimum. The costs are nonnegative and have a common denominator. A call opponent unfolds to F[S(t)] at cost at most 10. Follow the projected walk from the phase side to U. Its first J there is either against the old S(t), or against the first raw call or certificate loop. In all cases this gives a candidate in (5) at most the initial price plus 10−μ, impossible at a minimum. An arm U is treated as S(I). A raw certificate arm bearing a new z pays its new s exactly through its fee. No prices are added across J slots. Thus the minimum is attained by a certificate.

Write H=ℓ(v,z)+φ(v)=M−s. Compare z to F[z] at additional price e. At the first J at U, a new loop would give M≤H+e−μ. If it sees the old z instead, we have H≤ℓ(Dv,z)+φ(Dv)≤H+e−μ. Either alternative implies e≥μ, even with the original constant saving. In the paid version a new loop is impossible because e≤c<s. Thus the same certificate text meets two successive phases at these bounds.

**A second bound in the paid version.** Minimize J=ℓ(v,w)+φ(v)+φ(w) over distinct phases in V. There must be a loop at U in a minimizing comparison. Without one the direct comparison at U is between Dv and Dw, still distinct, with the weighted price smaller by 2μ. At the first loop from each side we separately obtain M≤J−μ−φ(w) and M≤J−μ−φ(v). Put λ equal to the second smallest potential on V, allowing repeated values. By the triangle through the same z from (5), using the previous two successive phases,

    M+μ+λ ≤ J ≤ 2(M−s)+e−μ,          M ≥ 2s+2μ+λ−e.

For the two-row test of §3 with that enumeration installed in the paid operator, μ=50, φ(P)=0, φ(Q)=50, λ=50. Thus e≥50. The unweighted price satisfies

    ℓ(P,Q)=J−50 ≥ 2(c+3)²+200−c ≥ 5768.

This is a necessary bound, not separation. The same conditional argument gives e≥50 in the original constant-saving version, without the 5768 bound. The inequalities have no contradiction at arbitrarily large finite M.

**Limits of this route.** Using a fixedness proof for z and a subsequent comparison of R with z twice may cost 2ℓ(R,z)+c. The printer can pay for c. It has not been supplied that later comparison. The doubling issue has an explicit λ control in [Moving phase §2](../moving-phase.md#2-which-collisions-are-possible), and [Synchronous phase §5](../synchronous-phase.md#5-what-a-collapse-of-the-delayed-swaps-would-cost) gives related bounds for another operator. Neither of those controls decides this λ cycle. The two-row example here is an actual family of β equations in the certified operator. The variants are specified separately, so a cost bound for the paid variant is never transferred to the original operator. The choice whether its phases meet remains open. Freeze direct triangle, addition across different J slots, and repeated charging of the same proof at this point. The no-inverse result in [inverse](inverse.md) does not depend on resolving the choice.

**Next decisive question.** In this two-row test, can one rule out the old z comparison at both successive phases of a minimizing paid proof by a property of the same finite β derivation? A bound assumed for all alternative spellings of U would not suffice as a realized test. The gap and cut arguments have reduced the remaining early question to a specific periodicity issue even in this simplest instance.
