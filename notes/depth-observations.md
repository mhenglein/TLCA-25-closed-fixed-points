# What a collision tells us about an applied list

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7795341706) · [Depth](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7795438840) · [Kernel](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7795533451) · [Receivers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7795613392) · [Negative scores](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7795686326) · [Checks](../reviews/depth-observations.md)

A closed H has the following alternative in pure β, including on divergent inputs.

* The single map of §1 injects **all closed β-classes** into its fixed classes.
* Otherwise every point on a complete history of H gives the same [full tree depth](independent-copies.md#1-the-depth-formula) in each context. More precisely, success to a given finite depth at one such point is equivalent to success on Hᵏ z for some k at a **free** z. The implication to the open test also works for an intermediate set between the first two intersections of images.
* In the latter case we can identify the points on complete histories in a λ-theory which preserves all normal forms and in which the [applied list formula](open-payloads.md#1-applied-labels) still holds, with β replaced by the new equality. This includes a copied parameter such as the key in [Key feedback](key-feedback.md#2-making-the-keys-visible). We can even specify which pairs generate the theory, subject to a backwards condition.

[Local erasure §6](local-erasure.md#6-simultaneous-changes-to-tagged-calls) proves the unapplied kernel in the theory there at a specified pair of normal tags. The proof below uses one collision at **arbitrary inequivalent** tags, allows arbitrary receivers and does not need a diamond of contextual changes. In §5 an infinite example defeats a converse even under changes of operator. These are ordinary proofs. [TLCA 25](../research/problem.md) remains open.

## 1. One open test

Use finite terms, with capture avoided throughout. Write = for β. Set D₁ = ⋂ₙ im Hⁿ on closed classes and D₂ = ⋂ₙ Hⁿ(D₁). A complete history at X has X₀ = X and H Xᵢ₊₁ = Xᵢ for i ≥ 0 with all Xᵢ closed. This gives X in D₂, as happens at any periodic point.

Use exactly the [seven-binder call](guarded-observations.md#1-reading-a-collision-twice) with normal R,Q decoding H by R z Q = H z at a free z. D denotes five unused binders and the bar on t denotes the five arguments t,I,I,I,I with I the identity.

    V(t) = λv D h.h (v v t̄ R Q)          N(s,t) = V(s) V(t)
    P(x) = λD h.h x                      U(t) = N(t,t) t̄ R Q.

One contraction at N gives P(N(t,t) s̄ R Q), which equals P(U(t)) since the next unfolding discards the five arguments. Thus H U(t) = U(t). The map in the first alternative is λt.U(t).

Consider a predicate O of terms, including open terms. Require β-invariance, stability under substitutions of external parameters and the following perpendicularity at fresh x,y.

    O(T(a,y)) and O(T(x,b)) imply O(T(x,y))                       (1)

Here a,b are closed. Other names may remain free. Also require the following finite cut. In every context C, for any tags s,t, even with external variables, require

    O(C[N(s,t)]) implies O(C[P(Hᵏ z)]) for all large k, z fresh.    (2)

We use capture-free contexts, with several occurrences allowed. We will only need tags that do not use any local name at a site. The predicate may have fixed syntax of its own, chosen before the fresh names.

**Claim.** Suppose U(a) = U(b) for inequivalent closed a,b. There is one positive p depending on this join alone such that for every O as above, every C and every X in Hᵖ(D₁),

    O(C[X])   iff   O(C[Hᵏ z]) for some k at a fresh z.            (3)

This range contains D₂ and is contained in D₁. Thus the reverse implication is immediate by substitution. We make no assertion that a point of D₁ always has a p-step predecessor in D₁.

**Proof.** A mixed seed N(s,t) in any such context has the same test result as P(U(I)). For one direction use (2) and fill z by U(I). For the other, start at N(I,I) and fill by U(t). In particular all U give the same tests. A successful test on U(t) also cuts to Hᵏ z for all large k. For this last statement first write U(t) = N(t,t) t̄ R Q and use P(w) t̄ R Q = H w.

Take a finite join of U(a),U(b). Follow the initial N on each side as in [Paired feedback](paired-feedback.md). Substitution copies or erases whole seeds, and inside one only the tags can reduce, except for the root step creating a new seed with generation increased by one. Start at generation zero. Within either reading the marks are disjoint and closed. Opposite marks cannot coincide since the tags would join. The only proper overlaps are inside tags by normality of the remaining pieces of a half. Choose p greater than every generation used. In either reading replacing all surviving marks at generation g by P(H^{p−1−g} x) gives Hᵖ x up to β. This follows at the unfolding by decoding and at ordinary steps by substitution.

In the common term replace just the **maximal** marks in the union by this formula with x for side a and y for side b. Call the result M(x,y). Put A = U(a) = U(b). In any context M(x,A) passes exactly the tests of Hᵖ x. Restore the maximal b marks by β. The difference from the full a reading consists only of changes inside their tags. These do not affect O, by the mixed seed argument even with x free. The marks were closed before the change, and a new x remains free. The same holds for M(A,x). This gives test equivalence on both axes, without requiring open β-equalities there.

Write X = Hᵖ t with t in D₁. If O(C[X]), both C[M(t,A)] and C[M(A,t)] pass. Cut A to Hᵏ z with one sufficiently large k. Write t = Hᵏ b′. Apply (1) to C[M(Hᵏ x,Hᵏ y)] at b′ on the two axes. Fill y by A. The first axis gives O(C[H^{p+k} x]), as required.

## 2. Which predicates work?

**Exact answers.** Equality to any specified closed W satisfies (1). Project reductions from the two instances back to the open term and join there, as in [C005](../research/claims/C005.md). In more detail, from T(a,y) = W lift a reduction to a closed term back through substitution for x. The lift may leave arbitrary spines headed by x covering parts of the answer. Those spines can include y. Similarly the other lift leaves y spines covering any surviving x. At a common open reduct, every surviving y must therefore be under an x spine and every surviving x under a y spine. Outermost occurrences exclude both. The resulting closed term equals W by specialization. We used that the spines headed by a free letter can only be copied, erased, have their arguments reduced or acquire further arguments. The assertion that the lift leaves the other free name only in such spines follows from the [projection through substitution](../formal/FrontierResearch/Recurrence.lean#L115).

For (2) it suffices that each reduct of W can be advanced to one containing no literal N(s,t) for any tags. Join the successful observation to such an endpoint. No seed can survive. Read through this finite proof with terminal Hᵏ z as above, now replacing generation g by P(H^{k−g} z) since the original site was N itself. This works also for open tags. Examples include normal forms and Ω = (λx.x x)(λx.x x). No general cut for exact answers is assumed.

**Depth.** Use the two unthreaded [§95 lists](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#95-replacing-leaves-independently) as in [Independent copies §1](independent-copies.md#1-the-depth-formula). At depth zero take all terms. At depth n+1 require a reduct displaying the pair with both fields finished and **all** structural payloads of both fields satisfying depth n. Keep local variables free in the recursive tests. Here use the actual full-depth property of the prints in the cited argument for β-invariance. Stability under external substitution holds by specializing the witness. Condition (1) follows by [mask union](masked-returns.md#2-a-certificate-permitting-independent-fillings) at T(a,b) for the two separate groups of insertions. For (2) expose the whole finite witness at once. Outside its last payloads, the only redexes are at the five- and three-binder generators. A surviving seed starts with a seven-binder operator so must be inside a last payload. The reading for (2) therefore still gives the depth.

**A single stage with unrestricted data.** No hypothesis on the prints is needed for this test. Use the [applied A123 notation](open-payloads.md#1-applied-labels) with index i, numeral ī and successor s(t). Here is the syntax to be recognized, written for the five-step list.

    f* = λf g t y z.f f g t □ ((f f g s(t) y (g f g s(t))) z)
    g* = λf g t.(f f g s(t) □ (g f g s(t))) (g f g t)
    forest at i      f* f* g* ī □ tailᵢ
    tail at i        g* f* g* ī   or   (forest at i+1) tailᵢ

Each square is independent arbitrary syntax in its local scope. This includes both generator print positions. All copies of generators are independent. For the six-step version add a bound c after t, pass c unchanged after each index in the generator bodies, and admit an arbitrary independent term after each numeral in the forests and base tails. The test asks for **some** reduct that is a forest at zero. We do not prescribe the number of descendants.

Full developments inside the squares, threads and independent generators followed by the complete five and three steps (six and four with a thread) give cofinal finished forests as in [A123](finite-without-return.md#cofinal-finite-forests). In a block only the exposed generator print can use the local variables arbitrarily. It becomes a whole field, regardless of what computation the supplied variables create in it. For the rest the head steps simply pass on a copy of the appropriate operands. This proves β-invariance. Substitution preserves these witnesses.

For (1) use the same mask union argument, here with squares and thread arguments as the last payloads. To spell out why the change of syntax is allowed, a fresh hole head with any stack is impossible in required syntax. Generator heads, variable spines, normal successors and numerals are prescribed, and the only demand on the arbitrary data is their position. A reduction with a mask can therefore be replayed with arbitrary fillings. Bits carried by a successful mask end in the data. This remains true on further reduction to a finished forest. Weak head factorization at a stage forces a whole number of blocks before stopping at its original arity. The internal suffix only reduces operands and the head body separately. An applied child cannot reduce to a base tail because its immediate operator has no binder reduct. A base tail giving an applied child must complete its block since before then its immediate operator can still expose a binder. Induct in the smaller finished targets. In the blocks a bit in a generator print can be copied with the generator or become part of a whole field. A bit on a thread can also be passed with the thread. It cannot enter required syntax. Thus carry both sets of bits to a common finished refinement, where both sets are in data, and apply the mask rule back along the path with their union. This proves (1). For (2) all exterior redexes again have fewer than seven initial binders on the operator. The same proof works with an outside λa and prescribed wrappers a □, including inside both generators, for the unapplied test.

## 3. Exact kernels through generated equations

For any collection of operators H with the collision of §1, specify pairs (X,Y) at each H. Require each selected pair to have a selected predecessor pair (X′,Y′), so H X′ = X and H Y′ = Y. Alternatively allow any set of pairs of points on complete histories for which such predecessors can be found already equal in the theory generated below at **each finite length**. This permits all pairs on complete histories, all pairs of periodic points, or just a single pair of fixed points. Let R be the λ-theory generated by β and these selected equations. The decoder of §1 may depend on H. Include only points on complete histories in either formulation.

The equations of R are exactly finite chains of β-conversions and contextual replacements in either direction by the generating equations. This description already respects substitution, since the replaced terms are closed. Thus by (3) the tests in §2 agree throughout R, using (2) at every generating operator for an exact answer. In particular the R-class of a normal form or Ω is just its β-class. R is consistent and directly indecomposable. Indeed δ e R I for δ = λw z.w z z implies δ e = I and gives an actual projection by [Boolean extensions §2](boolean-extensions.md#2-selectors-and-products). A nontrivial product would give another such choice.

Take [the A123 list J](open-payloads.md#1-applied-labels), with actual front and back expressions E(t),D(t) and printed terms Pᵢ,Qᵢ. Require E(t) to have head t at the free index. We also allow the six-step implementation with a fixed initial thread B, copied literally, and front and back programs E(t,c),D(t,c) using that parameter. At ī,B these must give Pᵢ,Qᵢ. For the receiver conclusion require the open front expression to admit a substitution of its local parameters giving a fresh argument. The unthreaded case works by substituting a constant function of the head arity for t. We drop this last requirement for the fixed-receiver conclusion. In particular a threaded print with a pair constructor at the front needs no argument recovery for that conclusion.

Write ≈ᵤ for the least **equivalence** on terms containing R and every pair u Pᵢ,u Qᵢ. No closure of the extra pairs under contexts or substitutions is intended. For open u,M,N,v, at a fresh a,

    (J M) u R (J N) v   iff   u a R v a   and   u M ≈ᵤ u N.        (4)

For equal receivers this holds with no recovery hypothesis. The unapplied kernel is exactly the least equivalence containing R and the pairs Pᵢ,Qᵢ. Indeed apply at I for necessity. For sufficiency the links are realized by β in the unapplied list, by expanding a root against a base tail at the print index and transporting that equality back through the earlier indices. This also realizes each link between **whole** fields u Pᵢ,u Qᵢ, even if the initial field position is left unrestricted. Thus for (4) at fixed u the reverse implication follows by varying that position. If u a R v a, substitution gives agreement everywhere the receiver is used, including in the generator bodies and the initial field. There is no η inference.

### Reading the forward implication

Call a forest of §2 good for u when the print squares of all generators agree in R, with their bound names free, with the appropriate u E(t) or u D(t), using also c where applicable. A threaded forest must have every thread operand R-equal to B. Whole fields are unrestricted. For any integer weight w constant on ≈ᵤ classes give a good forest the score

    sum of w on all whole fields
        minus w(u Pᵢ) for each child added to a tail at i.

This is well defined on terms with a good representative up to β. In a complete head block, one child and one new field are added. The latter agrees in R with u Pᵢ or u Qᵢ, even if the generator used extra local variables inside that square. Substitute all supplied operands in the open R equality. This proves preservation through each block. Other changes to data by β preserve the conditions and the score. In comparing to a finished reduct, use the stage and tail factorization of §2 on the **same index**, allowing intermediate index expressions equal to the correct numerals. This gives preservation between finished representatives, and cofinality gives the common finished comparison at a join. The same argument shows all such finished reducts are good.

It remains to propagate possession of a good representative and its score through one contextual change C[X] to C[Y]. By (3) the expression C[Hᵏ z] has a finished forest representative F(z) in the **unrestricted** sense of §2. Take k-step predecessors Xₖ,Yₖ with Xₖ R Yₖ. Then F(Xₖ),F(Yₖ) have the same exterior and R-equal data in corresponding positions, and represent the two sides up to β.

Join F(Xₖ) to the good representative and finish the join again from the good side. On the F(Xₖ) path factor each stage and tail comparison as in §2. Replay just the complete blocks at corresponding nodes of F(Yₖ), normalizing new indices. The outcome is finished with the same exterior and corresponding data still R-equal. Indeed passing or copying a field or thread preserves this assertion. Instantiating corresponding generator squares preserves it by substitution and congruence, and internal reductions in data require no matching reductions. The restricted suffix at a block boundary acts on the tail by a smaller such comparison. The same recursion applies to the two children of an applied tail. Thus this argument works even when the first generator of the unrestricted representative **disappears**. No claim of goodness is made before refinement. At the end the other side inherits goodness and the same score.

Transport from (J M) u along the whole derivation. Finish a join of the resulting good representative with the literal (J N) v. This forest is good for both receivers, by preservation under β on each side. At a front generator this gives u E(t) R v E(t) at the local variables. Recover u a R v a by the stated substitution. With the common receiver now fixed to u, transport any score along the resulting chain between (J M) u and (J N) u. Thus w(u M) = w(u N). Use the indicator of the ≈ᵤ class of u M. This proves (4).

## 4. A classifier with unprinted inputs at both layers

Suppose the lists in a nested observation are injective. Their printed pairs are already equal in β. Thus if two complete histories of H give different normal forms under such layers, by §3 there is an injection into the fixed classes of H. We can use any number of layers. In particular this works when each step of the observation is an applied list at I. For a common arbitrary receiver one has to continue with the **received** inputs as in (4).

Could we just require all the successive inputs to be **unprinted**? Here is a counterexample that works for every finite classification of a c.e. promise by a computable β-invariant function. Equivalently let W₀,…,Wₙ₋₁ be disjoint nonempty c.e. sets of closed terms saturated under β. Take n ≥ 2. There is a single unthreaded A123 list J such that, writing [u] = λb.b u with b fresh,

* [u] and J([u]) are unprinted for every closed u. Here unprinted means inequivalent to every printed term.
* D(u) = J(J([u])) is injective on all closed β-classes.
* One ordinary closed operation on x,u₀,…,uₙ₋₁ gives D(uᵢ) whenever x belongs to Wᵢ. The alternatives are arbitrary closed terms.

For one class per color, even the links needed to recognize correct guesses can be omitted. In this case all nontrivial links join forests **outside** the image of J. The operation need only satisfy the equations on closed inputs.

### Construction

Use the [A123 notation](finite-without-return.md#2-normal-generators) with the wrapper included in Hᵢ, so Hᵢ(u,T) has field a u and Bᵢ(u) = Hᵢ(u,Gᵢ). A forest V at level i can be lifted to a label Lᵢ(V) by successively replacing it with Hⱼ(Pⱼ,V Gⱼ) for j descending from i−1 through 0 and finally abstracting a. Write a fresh a at all these positions. In particular Lᵢ(Bᵢ(u)) = J(u) by reversing root expansions.

Choose samples aᵢ in Wᵢ. Let pᵢ(x) = Ω ⟨ī,x⟩ with a Church pair and numeral, and cᵢ = pᵢ(aᵢ). At i < n take Pᵢ = Qᵢ = cᵢ. Form the finite templates

    Kᵢ(u,x) = Lᵢ(Hᵢ([u], Bᵢ₊₁(pᵢ(x)) Gᵢ)),
    d = K₀(I,a₁).

At n print d against itself. At higher levels print the following pairs, repeating each arbitrarily high and using d against itself on unsuccessful finite trials.

    pᵢ(x) — cᵢ             if x belongs to Wᵢ
    Kᵢ(u,x) — d            if x belongs to some Wⱼ with j ≠ i, any closed u.

These are instructions on syntax and finite enumeration witnesses. The printer can construct its own installed generator texts by [ordinary index self-reference](normal-programs.md) and the templates use only these texts and the first n known endpoints. No print has to be run to construct the syntax of d or any K. For singleton β-classes the first kind of link is already trivial and can be omitted.

Give weight one to the β-classes in pᵢ(Wᵢ) and zero elsewhere. This respects all the prints since Ω cancels, the colors are disjoint, different indices are distinct, and each K is an abstraction. The score of Kᵢ(u,x) at a mismatch is −1. The lifting stages contribute zero net change, [u] contributes zero and the child costs one with a payload of weight zero. An initial J label has nonnegative score. Thus no mismatch, including d, equals any J label. The other prints are zeros. No mismatch equals [u] either, as the body of the mismatch under its first binder has no weak head normal form, whereas the body b u has a variable head. This proves both unprinted claims and hence the injection by the β-kernel twice and cancellation of the box.

For a match, cofinal repetition realizes equality of the two p payloads **at level i+1**. Reverse the base tail expansion at i. This yields Kᵢ(u,x) = J([u]). For a mismatch we have

    Bₙ₊₁(Kᵢ(u,x)) = Bₙ₊₁(d).

With Vᵢ = Kᵢ(uᵢ,x), the selector returns the following label with right-associated tail.

    Lₙ(Hₙ(V₀, Bₙ₊₁(V₁) ( … (Bₙ₊₁(Vₙ₋₁) Gₙ) … ))).

Replace all mismatches by d, including one at the front if needed. For that replacement expand the front once, use the equality at n+1 on the resulting first child and reverse the expansion. Remove defaults after the match by reversing tail expansions, then those before the match by reversing front expansions. This gives precisely D(uᵢ). Abstracting the arguments gives an ordinary program with no inspection of the input syntax.

For example use two distinct fixed classes of the operator in §5 as the two promise classes. All depths and exact tests of §2 agree in every context on those two points, yet the operation gives distinct double labels of any two distinct normal forms. In the theory identifying the points, the two double labels necessarily agree. Section 3 accounts for this. The wrong-color forests can now agree with the corresponding J labels, so the extra printed links bridge them. This also explains why preservation of the full list kernel need not give cancellation of a restriction to a β-injective domain. In [Boolean extensions §4](boolean-extensions.md#4-requiring-rules-by-cancellation-of-one-closed-term) a new premise equality can itself join the two auxiliary tags of a rule.

## 5. Why this family of tests can miss a difference

Take C with unique periodic class A of rate at most one and with infinitely many other fixed classes, as in [Binary spellings §§1–5](binary-spellings.md#1-rate-on-a-periodic-class). Recall the rate uses parallel rounds on the path **from** a periodic X to a join with Cⁿ X, divided by n, taking the infimum over return lengths. Every U(t) for C has rate at most one. Indeed a single seed contraction gives a template on U(t) openly equal to C applied to its hole. Repeat inside, and make the open comparison at all layers simultaneously at an additional bounded cost. This is [the short computation bound](binary-spellings.md#2-the-short-computations). Hence all of these U give A, for every decoder. By (3) the tests cannot distinguish even two distinct fixed points of C. For an exact test at another fixed point the cut hypothesis must fail somewhere, since (1) holds.

This persists through **every open rotation** Cʳ z = P(Q z), r ≥ 1, with P,Q closed and G z = Q(P z). The two maps give inverse bijections of the fixed sets of G and Cʳ. For a bare U of G the same argument gives a cost at most n plus a constant from P U to a join with C^(rn)(P U), since P(Gⁿ U) has the n nested P,Q layers and the open equation can be compared simultaneously. Here the exponent means r times n. Thus P U has C-rate at most 1/r, giving P U = A and U = Q A. This includes rotations chosen with full knowledge of C.

There is a different uniformity condition that also suffices. Let G(f),P(f) be open expressions, and assume P(f) maps fixed points of G(f) injectively into **periodic points** of f for every closed f. Take any one open expression Z(f) giving a fixed point of G(f) for every closed f. Then P(f)(Z(f)) passes [both divergent tests](closed-choices.md#1-which-programs-agree), so at f = C it gives A by [Binary spellings §3](binary-spellings.md#3-one-list-for-every-short-return). Hence **all** such Z have the same value at C. In applying this observation to (3), one still needs the literal collision at G(C). It suffices that the two calls be given by such uniform expressions, for example by a decoder normal at a free parameter whose specialization at C is still the required normal decoder. Recompiling the syntax at each input is not an open expression.

### Remaining question

Can one use the selector of §4 on a finite set of targets defined with the very same labels? Two problems would remain even after spelling out the self-reference. The classification assumes disjointness before proving its injection, and prescribing the answers on the promise imposes no restriction on fixed points outside it. The question is whether one can enforce those two conditions separately, or instead exhibit a family of extra fixed points for the resulting syntax.
