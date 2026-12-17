# Testing a marked cycle in both directions

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7800862182) · [Failed comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7801001908) · [Survivors](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7801283400) · [Checks](../reviews/moving-phase.md)

**Question.** Can a closed injection F have a unique fixed class p and a single other orbit returning at two? Its square would have exactly three fixed classes. Test a prescribed swap in the [construction for acyclic actions](fixed-endpoint.md). We can now distinguish three issues.

* If we release every fixedness proof to p, the fixed count of F is one. Any prescribed cycle survives in full or merges into p. Surviving cycles are disjoint, including at equal periods. Their costs of comparison with iterates grow at least linearly in one direction and are bounded in the other. A finite count for the square would force **every** test of §4 at period two to give p, even with independent delays of arbitrary sizes.
* Releasing only proofs of sufficiently low forward rate **does** preserve the prescribed cycles while merging all periodic classes below the threshold into p. But then at **every** period there are disjoint additional cycles given by a closed injection of all closed classes. We can prescribe arbitrarily large rates independently in the two directions on the same orbits.
* In particular a high cost in the reverse direction is possible even when the period is one, the first direction is expensive too, and the fixed point has no printed input anywhere on its orbit. Using only literal returns by reduction as representatives misses entire families.

The first operator is the live candidate. Neither survival nor coverage of the square has been established there. These are ordinary arguments about all finite closed terms under pure β, including nonnormal terms. [TLCA 25](../research/problem.md) remains open.

## 1. Two schedules

Write F[x] for a literal template with x inserted. Write d(u,v) for the least number of parallel β rounds from u to a common reduct with v, or infinity. The other arm has no bound. We use [parallel rectangles](join-cost.md#1-what-changes-when-we-apply-f), including the triangle inequality, and [exact weak-head factorization](../research/claims/C019.md) with the [restricted budget](../formal/FrontierResearch/Directed/Budget.lean#L84). For a periodic X define

    ρ⁺(X) = inf d(X,Fⁿ[X])/n,             ρ⁻(X) = inf d(Fⁿ[X],X)/n,

over positive returns n. These are limits along those returns by subadditivity. As in [Binary spellings §1](binary-spellings.md#1-rate-on-a-periodic-class), simultaneous substitution preserves a common budget, so changing the open template by β costs a constant independent of n. Changing X costs at most the sum of its two conversion prices. One may use the operator λx.F[x] applied n times. Both rates are constant along a periodic orbit by applying F to comparisons and going around the orbit.

Use the literal normal list L of [Fixed endpoint §§2–3](fixed-endpoint.md#2-printing-the-links), with spine numerals and two different final tags. Use distinct normal numerals for all displayed numbers and literal Church pairs. Put

    F[z] = L(⟨0,z⟩),       Xᵢ = L(⟨1,i⟩),       p = L(⟨2,I⟩).

Choose any finite permutation σ. Print just these links, with a reflexive filler of tag 4 on unused addresses.

| Link | Colour of both ends |
| --- | --- |
| ⟨1,σ(i)⟩ — ⟨0,Xᵢ⟩ | σ(i) |
| ⟨2,I⟩ — ⟨0,p⟩ | * |
| ⟨2,I⟩ — ⟨0,S⟩ for each release | * |

Here a release is an instruction identifying F[S] with p. Fix an integer B ≥ 2. The two schedules use separate literal programs.

1. **Fixed proofs.** Release S=q for every closed q with an actual proof q=F[q].
2. **Rate test.** For every closed q, n≥1 and finite witness d(q,Fⁿ[q])≤i<Bn, put r=ln for a sufficiently large positive l. Use S=Fʳ⁻¹[D_q], with D_q reducing to q and the details in §3. Superscript r−1 denotes iteration of the template.

Both schedules give F[Xᵢ]=X_{σ(i)} and F[p]=p. Every release gives F[S]=p and S=p, the latter because S is periodic. Indeed if F[S]=p and Fᵗ[S]=S then S=Fᵗ⁻¹[p]=p. In the second schedule q=p as well, since Fʳ[q]=q. Thus the first schedule gives p as the unique fixed class, and the second gives exactly p among periodic classes with ρ⁺<B. For membership of p below the threshold take the one-step fixed point V V with V=λv.F[v v]. It has ρ⁺≤1 and is released. In fact p has ρ⁺=0 in the second schedule by using V=λv.Fⁿ[v v] for each n.

Both F are injections. On packet classes modulo β the kernel of L is precisely equivalence closure of the links. Each tag 1 vertex touches just one tag 0 vertex, and every edge at tag 2 has the same tag 0 neighbour up to β. No different tag 0 vertices connect. This argument does not require distinctness of the Xᵢ. The printed tag 0 arguments are exactly p and the names up to β. Call all other classes **unlisted**. The complement of this finite named set is preserved in both directions by F.

## 2. Which collisions are possible?

Place all action links at sufficiently large indices k, at least B+2. In a join of two L outputs take the [matched finite expansions](ordered-links.md#2-actual-joins-including-unfinished-reductions) with the actual two budgets. We keep the raw prints at unnormalized indices as token sources. This applies even at an unfinished common endpoint. Each expansion adds one token with the colour of its instruction, and the final shapes agree. If the initial left token has colour i different from the right one, **some left token of colour i is matched to a different colour**. This follows by counting, with one more i on the left. At an old tag 0 input F[y] on the right, use * as colour regardless of the origin of y.

Against Xᵢ on the left, this crossing can only be at tag 0 since tag 1 determines its colour. The left packet comes from the action with predecessor j=σ⁻¹(i). It has second field Xⱼ. The right one may be old or printed. Two different coloured prints have different raw origins. By [the prefix calculation](fixed-endpoint.md#3-charging-a-match-between-different-colours), normalizing the two index arguments at the sources costs at most one extra on the left due to the right normalization. By exact head factorization the new common endpoint is a binder, since otherwise different final normal tags persist. An old literal packet on the right is already a binder. The left arm pays at least k+3 rounds to expose the dispatcher. Then force the first binder, retaining the remaining budget, and advance that binder to the intended packet for free on the left. If the right one needs b more rounds after its first binder to reach the desired spelling, pay b on the left by a rectangle. Thus with original left price a the two last fields have a comparison at left price at most

    a − (k+2) + b.                                                      (1)

For an old right input one may take b=0. The same argument when the **left** packet is already literal gives the bound a+1+b against a print, and a against an old packet. The fields project at these prices because the pair has rigid head. If both are printed, one can also deduct the right prefix on the right arm, as in the joint proof.

**No partial folds.** Any cycle meeting p consists entirely of p by applying F. Call all other cycles surviving. For the finite action and anchor outputs the right decoding bounds b are finite constants on their literal spellings. Choose all action addresses with k+2−b>B for all these constants. This is the sparse placement of Fixed endpoint, repeated at arbitrarily large addresses. If two different surviving positions coincide, minimize d(Xᵢ,Xⱼ) over such pairs. The crossing must use another action on the right, since any printed p or release would imply Xᵢ=p. The right action has another predecessor and that predecessor must survive too. Formula (1) gives a strictly smaller price, impossible. This proves the assertion even within one cycle.

**Rates at the surviving names.** For Xᵢ=Fⁿ[Xⱼ] surviving, compare the indicated spellings. At the crossing the right token must be old. Another action of different colour would identify different names, and all remaining tag 0 prints give p. Hence

    d(Xᵢ,Fⁿ[Xⱼ]) ≥ n B,        d(Fⁿ[Xⱼ],Xᵢ) ≤ C                         (2)

with C independent of n. The lower bound follows by n applications of (1). For the upper bound choose one actual join of F[Xᵤ] and X_{σ(u)} per action. To see uniformity, mark the old box a ⟨0,Xᵤ⟩ inside F[Xᵤ]. In a chosen join realize the link by expanding the exterior forest until this old packet is opposite the appropriate raw print, then reduce that print to the literal packet. On the F side leave Xᵤ untouched. This gives an open context Tᵤ with

    F[z] →* Tᵤ[z],      X_{σ(u)} →* Tᵤ[Xᵤ].

Indeed the marked wrapper moves as one unit through front expansions, and the literal reduction realizing a single link needs no changes inside it. Take C bounding the first paths with z free. On the Fⁿ side perform all n such open reductions simultaneously by parallel substitution, in order from the outside phase to the innermost one in the nested expression. On the Xᵢ side expand the corresponding names successively. This proves (2). The same upper bound argument applies to p by the anchor. In particular a surviving cycle has ρ⁺≥B, ρ⁻=0, whereas p has ρ⁺≤1.

**Why merely changing phases does not suffice.** The old tag 0 crossing can compare a fixed q to Xᵢ and then to its predecessor, paying again for the fixedness proof. A triangle through q can double both budgets, even with recurrent unfolding on actual terms. Let W(x)=λs.s x, let I be identity, and let h≥1. Write Iʰ⁻¹ for h−1 separate operands. Set

    N=λu₁…u_{h−1} r s.s (r Iʰ⁻¹ r),      U=N Iʰ⁻¹ N,        Wᵢ=Wⁱ(U),
    A=⟨W₀,W₂⟩,      D=⟨W₂,W₀⟩,       q=⟨W₁,W₁⟩.

Use the operator interchanging the fields by the Church projections and wrapping each in W. All three are fixed modulo β. Each register has just one possible contraction and needs h rounds per layer. Thus each of A,q and D,q has minimum simultaneous budgets (h,h), but A,D need (2h,2h). For their literal updated pairs, stripping W and undoing the interchange gives the opposite comparison with the same optimum. This example tests the proposed saving from recurrence. It does not implement the list.

## 3. Protecting all the cycles by a rate test

Here are details of the second dispatcher. They matter because a bound on the number of classes of released terms gives no bound on restoring their spellings.

Use the [normal guards and Scott accumulator](fixed-endpoint.md#literal-dispatch-and-sparse-addresses) for the two sides. Given a syntax number v, Eval on the literal Scott numeral for v reduces to that very closed syntax. The guard inserts a variable e at the head of applications to keep the program normal, and e becomes I at dispatch. Keep normal subexpressions unchanged. For nonrelease instructions use the previous dispatcher unchanged. For a release on the tag 0 side, in the head computation do the following.

1. Rebuild literal Scott numbers of q and λz.F[z] using two accumulations. Use as initial argument D_q the guarded evaluator on the first literal numeral with the guard set to I. Let b_q bound a forward path from that spelling to q. Compute it by search, independently of the argument giving the address.
2. Choose the least positive l with r=ln≥2 and b_q+li<rB. Build a nest of r−1 applications by tail recursion on a Scott counter. On successor pass as the new untouched accumulator the application of the evaluator on the literal operator number to the old accumulator, with the same guard convention. At zero give the result y to the continuation returning λw s.s 0 y. The fresh w discards the final tag.

All steps are syntax-uniform. In unguarded notation the iteration at operator number v is

    Yₜ (λf n y.n (λw s.s 0 y) (λj.f j ((Eval v) y))),

with Turing's fixed point Yₜ. The continuation and constructor with the variable y are normal. An installed identity guard does not change a head dispatch except by extra head steps. For an unreduced counter first consider its head calculation at fresh branches and then substitute the branches. This passes the accumulator without head work inside it. The guards in that argument are retained. Thus at the first binder of the released packet the inner nest consists of r−1 copies of one fixed guarded application template on D_q. Each such template reduces to literal F[z] on a free z by a fixed finite path, including the final substitution of z. Parallel substitution through the whole nest gives **one constant b** to the packet with second field

    S = Fʳ⁻¹[D_q].

In this step D_q stays untouched. It would be incorrect to charge a uniform price for decoding q itself. Enlarge b to cover the anchor and all action packets, and take b≥1. Compute b from the finite literal dispatchers and list text, by searching for the indicated reductions, with the template installed on a free variable. The active action addresses must satisfy k+2−b>B. The self-numeral construction of Fixed endpoint supplies both programs with their literal texts before any runtime test. Computing b does not require running an installed list. It uses just decoding to the required text. Likewise finite certificates refer to actual syntax and make no oracle calls. Padding need only enter the test on k. No infinite search for a successful certificate occurs at any single address.

**Comparison to a release.** From S there is a cyclic sequence of r steps of form Y to F[Y′]. Use the r−1 literal layers at zero price. For the last step,

    d(D_q,F[S]) ≤ b_q+li < rB.                                        (3)

Indeed advance to q and concatenate l copies of the certified comparison using the triangle and contexts. F[S]=Fʳ[D_q] reduces to Fʳ[q] on the unpriced arm. Thus each nonempty prefix of this block of length j has total cost < jB. The endpoints of a single step can use different joins.

**Separation.** Minimize d(Xᵢ,Y) over finite comparisons with Y another named position, p or any S. If Y is a named position or p, (1) gives an immediate decrease to another such comparison or one with S. Different action colours give different predecessor indices, without any separation hypothesis. If Y=S, follow (3). At each step pay the step price to change the opponent to F[Y′]. A new print at the crossing gives a comparison with another name, p or some S. The left saving exceeds B, also on that last step, and exceeds the accumulated prices when summed from the start of the block. Thus a new print contradicts minimality. The old alternative removes a layer, changing i to its predecessor. After r old alternatives we are back at S, strictly cheaper, also impossible.

This proves survival for arbitrary finite permutations with the second schedule. It does not show survival with the first. An unbounded last step on a block of length one would invalidate (3).

## 4. Two delays on the same orbit

Fix a positive period parameter m. Take integers h,g≥1. We give a closed program in an arbitrary closed label t. The first delay h measures exposure of m layers, and g measures the retained argument. Use Ω=(λx.x x)(λx.x x), O(t,u)=Ω t u and

    D=λv₁…v_g.Ω t (v_g Iᵍ⁻¹ v_g),    A₀=D Iᵍ⁻¹ D,     Aₖ₊₁=O(t,Aₖ).

The g−1 operands I and the final D are separate arguments. Thus A₀ →ᵍ A₁ and Aₖ →ᵍ Aₖ₊₁. We will use the [serial calculation](growing-inputs.md#5-arbitrarily-expensive-returns) for this explicit spine.

Write H_e[z] for F[z] with guards only on the initial stage and terminal heads. Insert e before f₀ f₀ and before g₀ f₀ there in the [A123 spelling](finite-without-return.md#2-normal-generators). Leave the normal generators, indices and old wrapper alone. Then H_I[z] reduces to F[z] in one parallel round on free z. Use the following literal terms.

    Q = λe z.H_eᵐ[z],
    N = λu₁…u_{h−1} r q t a.(q I) (r Iʰ⁻¹ r q t (Ω t a)),
    Zₖ(t) = N Iʰ⁻¹ N Q t Aₖ,          Zₖ,ⱼ(t) = Fʲ[Zₖ(t)]  (0≤j<m).

Here H_eᵐ nests m such templates, so Q is normal. The t binder in N is internal. Z₀ →* Zₖ by advancing just the last argument. At the first binder of the deterministic head path,

    Zₖ(t) →* H_Iᵐ[Zₖ₊₁(t)] →* Fᵐ[Zₖ₊₁(t)].                            (4)

Hence all these positions are periodic with return m. They may so far have smaller periods.

### What happens at a named position

For **either** schedule no Zₖ,ⱼ can equal a surviving name. Otherwise take the least d(Xᵢ,Zₖ,ⱼ(t)) over all hits. At j>0 the right is literal, and at j=0 exact factorization to the binder of (4) allows us to use the first binder on the right without increasing the price. Removing its guards costs at most one on the left. As in (2) the only possible crossing is to the old packet. Formula (1) then gives a strictly smaller hit, allowing k to increase at j=0. This exclusion also applies to any specialization of a productive program at F. With f free, such a program can expose arbitrarily many successive unary f heads. Its weak-head path gives f applied to another productive program. On installing λz.F[z] the first binder comes from that very F call, so the same argument applies, minimizing over all such programs.

Thus at fixed proofs the only possible listed hit is p. For each choice of the delays there are two possibilities at a label t. All phases equal p, or all are unlisted. If **any** label avoids p for these delays, §5 gives an injection on the avoiding labels. In fact a single closed program then gives avoiding labels injectively on all closed classes. Fix one avoiding spelling u and form a program W by the [waiting construction](exception-test.md#the-two-positions-and-a-waiting-program) on its own syntax. Wait for some closed t with Z₀(W t)=p and on first success return λx.u. Success contradicts the choice of u. Otherwise W has no abstraction reduct, so W t=W t′ implies t=t′ by confluence on applications. No argument has to be quoted by W since it enumerates all syntax and certificates. Consequently finiteness of Fix(Fᵐ) forces every one of these tests to give p, irrespective of its two delays.

### The rate schedule misses them all at large h

For this schedule use b from §3 and require

    R=h/m > B+b+1.

Allow variants of Zₖ with t and Aₖ independently replaced by any of their reducts in the final two operands. For the argument inside Aₖ keep the original spelling before these reductions. Each variant has the same class as Zₖ.

When a variant of Zₖ on the left meets any binder, h rounds are compulsory before the substitution for r is finished. Until that time only the initial spine step can advance the head. The dummy arguments and Q are normal, the only redex in N is Ω with its self-step, and reductions in the final two arguments are independent. Starting after these h rounds, advance the left to the literal Fᵐ layer of (4) without increasing the remaining left price. The new recursive argument is again an allowed variant at k+1, since Ω t′ a′ is a reduct of Ω t Aₖ. This argument allows a change of common endpoint.

Minimize

    d(Zₖ,ⱼ(t),Y) + j R

over variants, all k,j,t, and Y equal to p, any name or any S, assuming some finite comparison exists. The prices have bounded denominator m. As in §3, follow the block of a release if Y is such a spelling. Otherwise use Y itself. Now the left old packet has tag 0, after the compulsory h rounds when j=0. Follow that very packet through the matched expansions. Its opponent is a tag 0 print or the right old tag 0 field. In the printed case pay at most b+1 on the left to recover the next opponent, by the literal-left version of (1). In the old case the comparison to the next field costs nothing extra. In both cases decrement j modulo m, advancing k at the wrap. This saves R in the weighted price, since at wrap h−(m−1)R=R. Thus a print, or returning to S after one block, beats the minimum by the strict prefix estimate. The absence of an old tag 0 field at a name or p forces a print there. This proves that **all** these labels at every phase are unlisted.

## 5. Exact periods and two exact rates

Fix h,g,m and allow only labels whose orbits are unlisted. We prove, with inlined powers, that

    Z₀,ⱼ(t)=Z₀,ₖ(u)    iff    j=k and t=u,              0≤j,k<m,
    d(Zᵢ(t), Fⁿᵐ[Zⱼ(t)]) = max(nh+3, g max(0,j−i−n))      (n≥1),
    d(Fⁿᵐ[Zᵢ(t)], Zⱼ(t)) = g max(0,j+n−i)               (i,j,n≥0).       (5)

Superscript nm means n times m. Thus the orbits have exact period m, forward rate h/m and reverse rate g/m. This gives independent integers in the numerators with no condition on g beyond positivity in §4.

### Aligning one layer without changing the endpoint

Use either F or H_I for each of two outer layers, with arguments x,y on unlisted cycles. In any common reduct the two old wrappers have coincident occurrences, and hence we obtain a smaller join of x,y with the same upper bounds on the two numbers of rounds.

Here are details for the guards. Open the outer binder with a fresh a and mark a ⟨0,x⟩ in the first source and a ⟨0,y⟩ in the second. No such box can supply a binder. Inside it the closed argument can reduce independently and receives at most one round per parallel round, also in a copy, by parallel substitution. All exterior reductions replay with the box replaced by a fresh variable. No reduct can lose the box altogether. Otherwise the changed open expression would lose that variable. By confluence this would also be possible after removing the identity guards. But every reduct of the literal expression can continue to a [finished forest](finite-without-return.md#cofinal-finite-forests) retaining the old position. Equivalently replay with a fresh variable as payload inside the box. Both initial generators are normal and the stage blocks transport the old wrapper.

If the two sets of marked boxes were disjoint, they would stay disjoint on a common continuation, as exterior steps copy, move or erase whole boxes. Nesting is impossible because each field is closed with a still free at its wrapper. Continue by confluence to a finished forest from the first literal spelling with guards removed. Each history retains at least one box. Each such box occurs at an actual packet site. It has free head a, so cannot be inside any closed packet. Outside the packet sites any other occurrence of the head a applied to an operand is in normal syntax, whereas these operands cannot normalize. Indeed a point on a periodic orbit of F has a spelling as an L output with an infinite head run under the binder, precluding a normal form by confluence and head normalization. The shape of the finished forest also gives this location directly by inspection of the initial [generators](finite-without-return.md#2-normal-generators). The literal forest has only one packet with unlisted tag 0 argument, since all added packets are prints. This contradicts the two disjoint boxes. Therefore there is already coincidence in the original common reduct. Strip the wrapper and pair there. No budget for completing a forest was added.

### Applications and binders

Use the exact head path to (4). At every earlier stop before supplying a, the last operand descends from Aₖ. At stops **after supplying a but before the binder**, the last operand descends from Zₖ₊₁. These are the pending calls with operator Q I or its first contractum. The alternatives cannot coincide since the A terms are zeros, with no abstraction reduct, and the Z terms reach binders. At a binder the factorization gives a reduction from the literal guarded expression of (4) to the very endpoint. At each of these stops the restricted suffix respects the original budget on the operand or binder body.

For the first assertion of (5) choose a smallest common reduct over unequal phases or labels, allowing all argument indices on both sides and each of the j or k layers independently guarded or literal. Two pending terms require phase zero on both sides. At earlier stops the A operands identify the labels by cancellation after advancing each to expose Ω applied to the label and a further argument. At later stops we obtain a smaller join with both indices increased. At a binder expose m guarded layers at each phase zero and strip one layer by alignment. Decrementing phases modulo m preserves the disagreement and gives a smaller join. This proves the assertion.

### Counting the two directions

For the **reverse** price, compare Fⁿᵐ[Zᵢ] to Zⱼ. On the right expose (4) once per block by exact factorization, stripping m layers each time by alignment. This gives a join of Zᵢ and Z_{j+n} at no greater left price. At gap l=j+n−i>0 minimize the size of a putative join at price <gl over simultaneous shifts of these last two indices. Binders and later stops give smaller joins at the same gap by alignment or final operand projection. Earlier stops compare Aᵢ and A_{i+l}, with shifted indices if necessary. Strip i rigid O frames. Each further O from A₀ costs g rounds even when t reduces. Until the g operands have been consumed the immediate operator of the last application can expose an abstraction, unlike Ω t. Only one spine contraction is available per round. The final substitution creates the new recursive spine, whose first step cannot occur in that round. Thus l more frames require at least gl. This proves the lower bound. To attain the price expand the unpriced right side to Fⁿᵐ[Z_{j+n}] and advance the earlier A to the later spelling on whichever side is needed. This also proves the zero case.

On the **forward** arm toward nm literal layers with n≥1, use the compulsory h rounds at each of the first n−1 blocks as in §4. After the advance to literal layers project through the m common layers. Alignment preserves the remaining budget. The final variant must reach a binder. Its h initial rounds must be followed by at least three more to supply q,t,a. Before each supply the next binder application is not yet a redex, even if work is done underneath. This gives nh+3. For the other lower bound apply exact head factorization through (4) and alignment n times **without** deducting costs or advancing to variants. Use the case n=0 of the reverse formula at Z_{i+n}, Zⱼ.

For attainment develop only N Iʰ⁻¹ N in h rounds, leaving the three binders q,t,a. Repeat on the corresponding inner spine under those binders. After nh rounds supply all q binders together. In the next round supply all t binders and simultaneously contract the applications Q I. In the third round supply all a binders and contract the resulting applications at z together with both identity guards in every layer of their bodies. These are nested contractions of old redexes, propagating the outer arguments by parallel substitution. The result with the initial register untouched is Fⁿᵐ[Z_{i+n}]. The initial Aᵢ can advance independently through the same rounds, inserting idle rounds elsewhere if needed. Thus if j>i+n make up the deficit in parallel, otherwise advance the unpriced arm. This proves the maximum.

The forward upper bound never used unlistedness. For fixed proofs, if Fix(Fᵐ) is finite, take h=1 and i=j=0. By §4 all these tests equal p and **ρ⁺(p)≤1/m**. In particular finiteness at arbitrarily large powers would force ρ⁺(p)=0.

**Additional check.** For g>0 no representative of one of these orbits reduces to an actual positive iterate of itself under the closed operator, nor to such an iterate of any β-equivalent open template on itself. A forward path of this form would iterate by substitution and make the reverse rate zero. The same conclusion holds for a cycle of such literal steps returning to its starting spelling.

## 6. What this settles

For the swap with fixed proofs there is now a precise test of the proposed three-class count. The names must avoid p and every unlisted orbit must fail to return at two. If even one of the tests in §4 is unlisted at m=2, the square has infinitely many fixed classes. If they all equal p this says nothing about a different unlisted solution. In particular tests built from fixed point combinators alone cannot witness the marked positions.

For the rate schedule the swap always survives but the second requirement always fails. Taking m=1 in (5) already gives infinitely many fixed classes. In fact for **any** two positive rational rates with the first greater than B+b+1, take a common denominator m and the corresponding numerators h,g to obtain infinitely many disjoint orbits with those rates. All labels are allowed, including divergent ones. The orbit length in this assertion is the chosen common denominator. At fixed m the available rates here are the specified multiples of 1/m.

Freeze the searches based just on the old price potential, a smaller triangle through a repeated phase, simultaneous shortening of all marked positions, a rate cutoff, or a bounded reverse price on unlisted inputs. The independent delays show what the latter tests miss. The central question for the fixed-proof schedule is whether all the two-phase calls in (4) can equal p while X₀ and X₁ stay different. In particular, can such a return to p be forced to leave evidence on a *single* marked comparison without composing the two comparisons of §2?
