# What a list classifier remembers after application

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7760084928) · [Two inputs under binders](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7760123138) · [Erasure](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7760202692) · [Power test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7760389799) · [Observer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7760515174) · [Injection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7760571786) · [Checks](../reviews/open-payloads.md)

All equalities are pure β on finite untyped terms. Write S(F) for the full set of closed fixed classes of F. A zero has no abstraction reduct. No input is assumed normal. Let I = λx.x and Ω = (λx.x x)(λx.x x).

* There is a closed injection with **one periodic class** for which an observer can first become constant after **any prescribed positive number of iterations**. Before then it can still give infinitely many different closed answers. Thus finite fixed count does not give the [proposed bound](erasing-observations.md#1-the-first-loss-can-be-tested-by-a-stack) on finite erasure depths. The example extends to an injection preserving the periodic action of any given F.
* A different use of the same list implementation gives a **test for infinitely many fixed classes of an arbitrary F**. It suffices that at Ω and Ω I a single observer after one positive power of F gives a list label applied to the original input. The two labels can differ.
* The [finite reconstruction example](hidden-changes.md#3-varying-one-active-call) uses particular lists. At finite fixed count an observer reaching one of their specified labels at one periodic point cannot reach a different label at another. With the surrounding bound name admitted in the list, even outputs outside the label range are forced on a whole deep image.

These are ordinary arguments. All counts refer to the original operator unless explicitly restricted. No way is known here to force the input test or the specified label in an arbitrary hypothetical finite example. [Q001](../research/problem.md) is open.

## 1. Applied labels

Recall [A123](finite-without-return.md#2-normal-generators). Use a computable list of pairs of closed terms Pᵢ,Qᵢ. With the Church numeral ī and successor s(t) = λu v.u (t u v), choose E(t),D(t) normal with variable head t for t free, giving respectively Pᵢ,Qᵢ at ī. Use the ordinary guarded interpreter with each application L R replaced recursively by t I I L′ R′ and a top application in each program. For a parameter a set

    fₐ = λf g t y z.f f g t (a E(t)) ((f f g s(t) y (g f g s(t))) z)
    gₐ = λf g t.(f f g s(t) (a D(t)) (g f g s(t))) (g f g t)
    Gᵢ = gₐ fₐ gₐ ī
    Hᵢ(L,T) = fₐ fₐ gₐ ī L T,              Bᵢ(L) = Hᵢ(L,Gᵢ)
    J(M) = λa.B₀(a M).

Use capture-avoiding substitution throughout. Here L denotes the **whole** field, unlike the notation of A123 where the application a M is built into H. In J take a fresh for M. An expression J(M) can be supplied by a single closed map on M. In the applied body J(M) u use u in place of a throughout.

**Exact kernel.** For any u let ≈ᵤ be the least equivalence on terms containing β and the pairs u Pᵢ,u Qᵢ. Then, with a fresh,

    J(M) u = J(N) v    iff    u a = v a   and   u M ≈ᵤ u N.              (1)

This allows open M,N,u,v. The first equation is on applications to one fresh variable. There is no use of the η-rule.

A finished forest at i has form Hᵢ(L,T) with a tail T, which is either Gᵢ or a forest at i+1 applied to a tail at i. Permit arbitrary reducts of the designated fᵤ,gᵤ at **each** generator occurrence. Only their fields u E(t) and u D(t) can reduce, since the other heads in their bodies are variables. The five and three successive head steps for a forest and a base tail are unchanged. Up to reductions in the indices, generators and printed fields they give

    Hᵢ(L,T) →* Hᵢ(u Pᵢ, Bᵢ₊₁(L) T),          Gᵢ →* Bᵢ₊₁(u Qᵢ) Gᵢ.       (2)

As usual, the printed term is required only up to β. All occurrences of indices can be normalized to numerals. When reading an arbitrary reduction allow not yet normalized indices convertible to the correct numerals. Local binders are fresh for u, so changes in the index positions of a reduced printing expression agree with substitution into the original expression.

For a fixed u, the links are realized as in A123. At a link use a root expansion on one side and a tail expansion on the other. An equality one level higher transports down by expanding both roots once. Conversely, for any β-invariant integer weight w agreeing on the printed pairs u Pᵢ,u Qᵢ, assign scores

    score Hᵢ(L,T) = w(L) + score T,            score Gᵢ = 0,
    score (V T) at i = score V + score T − w(u Pᵢ).

To compare two forests, advance a join to a finished forest on one side. Indeed develop all pre-existing redexes inside out, **including** those in the generators and the whole fields, then finish the blocks (2) and normalize indices. In a block the developed second f is duplicated into both f positions. The old L stays an argument until forwarded whole to the next level, even if it is an abstraction. This advance extends a full development and hence is [cofinal](finite-without-return.md#cofinal-finite-forests).

Use [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) on the other reading. A forest runs forever with successive arities 5,4,3,2,1. A restricted suffix reduces the binder and operands separately. A finished forest therefore requires stopping at arity five. In particular its first operand is a reduct of fᵤ at every such stop. The score is preserved by the complete blocks, and the suffix reduces the whole field and the tail separately. A tail application cannot become a base G, since its operator has no binder reduct. A base G reaching a tail application must have taken its three head steps before the separate reductions, as the earlier immediate operators can still supply binders. These comparisons on strict subterms of the finished target prove score preservation by induction. Choose indicator weights of ≈ᵤ classes to get the reverse implication at fixed u.

For different u,v the same comparison of the first operand gives fᵤ = fᵥ. Compare the protected position u E(t) with v E(t) under its fresh t. One can replace E(t) by a fresh a in that comparison. Every surviving copy in a join is intact, since it is normal with head t. Every occurrence of t is in such a copy on either side. Two copies covering the same t must coincide by equal size. Hence u a = v a. Conversely this open equality identifies fᵤ,fᵥ and gᵤ,gᵥ by substitution, and also u N,v N. The fixed-u calculation completes (1).

## 2. All finite erasure depths

Let d_F(H) be the first n ≥ 0 such that H(Fⁿ z) has a reduct omitting z, with z fresh. Set it to infinity if there is no such n. Equivalently the expression is convertible to a closed term, by confluence. This condition persists at greater exponents.

Use **the literal list** with no prescribed identifications from [joint contractivity](contractive-tails.md#1-contracting-all-the-lists-together), taking just one list. Every printed pair is already β-equal. Indeed a pair is printed from a finite proof that the candidate tuple agrees after adjoining the equations of that construction. Once printed, every such generating equation is true by link realization, so the proof already holds in β. This is the [A149 argument](congruence-feedback.md#2-extra-links-that-pay-for-themselves). J is injective and has exactly one periodic point by contractivity and existence of a fixed point. It is important here that this is the literal A123 program. An arbitrary realization of the same kernel need not behave this way under application.

In this case (1) gives

    J(M) u = J(N) u    iff    u M = u N.                                  (3)

This is equality reflection, including on open inputs. In particular for closed u and M(z) open just in z, the left side as a function of M(z) loses z precisely when u M(z) does. Compare M(z) with M(I). Define

    u₀ = λx.I,      uₙ₊₁ = λm.m uₙ,       Hₙ z = z uₙ.

Each Hₙ has all closed classes as values by constant functions. H₀(J z) is equal openly to H₀(J I). For larger n, Hₙ₊₁(J z) has exactly the kernel of Hₙ(z) by (3). Hence d_J(Hₙ) = n+1. At every j ≤ n, even the equality test on **closed** inputs to Hₙ after j iterations is exactly that for Hₙ₋ⱼ, with infinite range. No bound works even for this one fixed injection J.

For any closed F put

    L(t) = ⟨F(π₁ t), J(t)⟩,
    V₀(t) = (π₂ t) u₀,        Vₙ₊₁(t) = (π₂ t) Vₙ

with Church pairs and ordinary projections. By [A149 §5](congruence-feedback.md#5-leaving-one-component-free) the first projection is a bijection from periodic classes of L onto those of F preserving the actions, including the complete fixed count. L is injective by second projection. V₀(L t) is openly constant and Vₙ₊₁(L t) has exactly the kernel of Vₙ(t). Each Vₙ attains every closed value by giving the pair a constant function as second field. Therefore the same depth calculation holds for L.

This answers the finite bound question in [Erasing observations](erasing-observations.md) negatively. It preserves all its conditional results and the [bounded-depth implication for a driver](driven-returns.md#the-case-of-bounded-erasure-depths). In particular (3) does not give an equation equating outputs one stage apart, or short syntax at late stages. It compares equalities at a single stage.

## 3. Two observations after one power

Let H,F be **any** closed terms and d > 0. Use a single J as in §1 with any closed list, with no restriction on its equivalence classes. Suppose

    H(Fᵈ t) = J(Mₜ) t            at t = Ω and t = Ω I.                     (4)

The Mₜ may be different arbitrary closed terms. No hypothesis is made on other inputs.

Set G(z) = H(Fᵈ z). Consider ordinary weak head steps. Use [projection of head events](open-speed.md#2-transporting-a-supply-of-an-argument), with ranks initially zero. Arity is the number of supplied arguments at the pop. Along a finite reduction every sufficiently high-rank event survives with the same arity and componentwise convertible binder and operands. Comparing initial zero labels with inherited labels changes all ranks by a bounded amount. Thus across a finite join one can match any sufficiently high event in either direction, with bounded change of rank. The bounds are fixed before choosing the event.

At either test t, the literal classifier after application runs forever with arities 5,4,3,2,1 repeating. Each block starts by copying fₜ to both positions of the new pair, so the ranks of the arity-five events tend to infinity. Each has first operand fₜ. Thus G(z) diverges at weak head with z still free. A binder is impossible and an exposed z would give at Ω an eventual single arity, bypassing the required high events. Hence all head steps and event ranks of G(z) persist identically after substitution. No node inside an inserted term can be a consumed binder on this run.

The arity-five events in G(z) have unbounded ranks. At every such event of sufficiently high rank the first operand R(z) satisfies

    R(z) = f_z                              openly.                       (5)

Indeed it specializes to fₜ on both tests. At Ω the half f with a replaced by Ω has only self-steps. The generators without substitution are normal, and this f has just one occurrence of Ω. Lift the reduction R(Ω) →* f_Ω with the input marked. A mark cannot deliver a binder. The constant reading contradicts the second test, since f with Ω I has only self-steps too and differs literally. This proves (5).

There is a fixed reader of that first operand giving z a for fresh a. Supply the five-place fourth projection as f, I as g, λp₁ … pₖ.a as t if E(t) has k arguments at its head t, and I,I as y,z in the definition of the generator. The fourth field is z applied to E at that chosen index. In particular

    G(X) = G(Y)    implies    X a = Y a                                  (6)

for arbitrary terms. Transfer a sufficiently high event across the join and apply the same reader on both sides. This implication requires no η-rule.

**Conclusion.** For every normal code Q with Q I = F, the following closed map of t is an injection into S(F). Different such codes have disjoint images.

    L = λd q a v w b.q I,       Pₜ = λr.r L Q t (r r),       Uₜ = Pₜ Pₜ.

In particular the count is infinite and distinct members of one image agree under every computable β-invariant classifier total on the fixed inputs, by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). The proof from here uses only divergence of G(z), unbounded ranks at one arity and a common reader giving z a at every sufficiently high event of that arity.

**Two substitutions even for overlapping marks.** Each mixed call Pₛ Pₜ reduces to Pₜ L Q s Uₜ and hence to Q I Uₜ, with arbitrary open labels. This is equal to F Uₜ and to Uₜ itself. Use the [mixed-call construction](return-phases.md#2-arbitrary-labels-and-codes). Suppose calls for different codes or inequivalent closed tags join. Track the two initial calls separately. On contraction mark the new successor, raising generation by one from an initial zero. Inside a surviving call only its tags can reduce, since Q is normal. Thus opposite marks at the end cannot coincide, and any proper overlap is inside a tag. All final marks are closed before cutting.

Choose p divisible by d, strictly greater than every generation on both paths. Cutting generation g to F^(p−g) z reads the join on each side as Fᵖ z. This follows at an activation by Pₜ L Q s w = F w, and at other steps by substitution. Now use **one variable per outermost mark** of the union in the common endpoint. At such a mark of generation g belonging to the first path put F^(p−g) xᵢ. At one belonging to the second put F^(p−g) yⱼ. This gives a template M(x,y) in the two lists alone. There are lists A(z),B(z) of openly fixed mixed calls with

    M(Δz,B(z)) = Fᵖ z = M(A(z),Δz),                                      (7)

where Δ repeats the indicated term to the required length, possibly zero. Indeed in the first reading, at each outermost second-path site use the actual mixed call there with any buried first-path cuts in its tags. Those cuts can mention z. This is Bⱼ(z), fixed by F even at free z, so its extra F^(p−g) makes no difference. Use the reverse choice for Aᵢ. The labels in one list need not agree, and neither list is assumed constant as z varies.

**One descent.** At any positive p divisible by d for which (7) holds, H applied to the template M cannot reach any of its free variables at weak head. Each would give a free head z in one of the readings, whereas G(F^(p−d) z) runs forever. A binder is impossible too. Transfer a high arity-five event from this G expression through the first equality, use the identical open head run of H applied to M for both substitutions, then transfer through the second equality. Choose the original rank high enough for both comparisons. The common reader on the first operand of this **one open event** gives a term N with

    N(Δz,B(z),a) = F^(p−d) z a = N(A(z),Δz,a).                           (8)

Suppose p > d and write Y(z) = F^(p−d) z.

* If Y exposes a binder, abstract a in N. This restores (7) at p−d by applying a known abstraction to a fresh variable and reabstracting.
* If Y diverges at weak head, put a = I. The open N with this substitution also diverges without reaching a slot variable, by the two readings. On either reading the result equals Y(z) I. The head run must reach an application with permanently pending final operand. Indeed factor a path to a common reduct with Y(z) I by [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284). At the end of its head prefix the immediate operator can no longer supply a binder, since the suffix still has a zero there. This is also true at that same step in the other reading. The open head run would have to reach a slot to change whether the operand is popped. Take the operator at this open stop for the next M. Application cancellation on both readings gives (7) at p−d.
* If Y has head z, already F z must have head z, since divergence or a binder at the outer layer persists on substitution. Every mixed call in A,B is then a zero even with z free. Its weak head evaluation restarts at the next call, possibly with more operands. Indeed Q I applied to a fresh variable also reaches that variable, so the return uses only head steps before reaching the supplied call. In (8) put a = I. A head z in both readings is impossible. An open head variable of either list is a zero on the opposite reading, and an open binder or divergence is excluded.

Thus reach (8) at p = d unless there is already a contradiction.

**The final cuts.** Both expressions in (8) reduce to the normal form z a. Mark each Bⱼ(z) in the first path, and each Aᵢ(z) in the second. No marked mixed call can survive at the normal form, since its root is a redex. This works even for nonnormal open tags. Take n a positive multiple of d exceeding all generations on these two finite paths. Cut the marked calls again at depth n, now using one common variable on each side. Renaming gives

    N(Δx,Δ(Fⁿ y),a) = x a,              N(Δ(Fⁿ x),Δy,a) = y a.

Substitution gives Fⁿ x a = Fⁿ y a. The terms before applying a have the same binder status by renaming. If they admit binders, reabstract a. Otherwise cancel the final argument along a common reduct. Either way Fⁿ x = Fⁿ y. Apply H and (6), and repeat in steps of d to get x a = y a for distinct free names. This contradiction proves the injection. ∎

The positive exponent is essential. With d = 0 take H(t) = J(I) t independently of F. Also a single test holds for a constant observer. At positive d the two tests are compatible, e.g. F(x) = J(I) x and H the identity at d = 1. Infinitude concerns all fixed points of F, even though the hypotheses inspect only two inputs of its power.

## 4. One positive label in a finite problem

Now return to the lists from [the reconstruction example](hidden-changes.md#3-varying-one-active-call). Fix k ≥ 2. Write **positive** for having a reduct λr.r A₁ … Aₙ with n > 0. Allow r in the arguments. Use all pairs of positive terms whose displayed arities agree modulo k, repeating every pair arbitrarily late. There are two versions.

1. The usual list allows only closed payloads.
2. The second version also allows the letter a free, where λa is the outer binder of the classifier. Enumerate the abstractions λa.M and apply them to a. Guard this final application too, so E(t,a),D(t,a) still have head t at free t. The free a in these programs occurs only as an operand. In particular with t free none of the generator occurrences of a as operator is applied to a literal abstraction. In this version write J[M] = λa.B₀(a M), **binding** any a in M. The actual closed map on names λa.M uses λp a.B₀(a (p a)). For the first list just take J[M] = J(M).

The forest expansions and score calculation with the letter a still rigid give exactly the prescribed kernel in either case. Use weights on terms open in a. Other free names may also be allowed in a comparison but the list itself has no such names. The new variables are independent of all internal binders. At a finished forest already representing a given label we can replace any payload with another in its listed block, independently. Indeed one expansion moves the old field into an ordinary forest one level higher where the link is still available. As in [the one-hit argument](hidden-changes.md#4-exhaustiveness-fails-for-every-operator), do this first at the descendants. We make no assertion about arbitrary changes of tree shape.

Let F have finite S(F). Let X ∈ D₂(F), so for every n some P in all the finite images satisfies Fⁿ P = X. In particular any periodic X qualifies. Suppose for closed H and positive M

    H X = J[M].                                                          (9)

**Result.** There exists b ≥ 1 such that for every closed t the following hold.

* With the second list H(Fᵇ t) = H X.
* With the first list any H(Fᵇ t) equal to **any closed label** J[N] must equal H X. If X is periodic and itself any label of an A123 closed list with normal variable-headed programs, or a zero, then H(Fᵇ t) = H X without any restriction on the output.

Thus even at one of the k labels as a periodic point of F itself, only one fixed class is possible under finiteness. Applying H to an arbitrary pair of periodic points cannot produce two different such labels either. In the version with a admitted, one periodic hit by a varying H in the sense of [A137](finite-sections.md#1-what-would-a-closed-representative-require) suffices for infinitude.

**Preparing the two reductions.** Use one normal-code family from §3. By finiteness the Uₜ are all equal on closed t by precompleteness. Take two different closed normal tags, obtaining a collision at U. Their marked calls have only their root redex, so at a join no opposite marks overlap. The proof of (7), now using just one variable for each side and restoring the other group to U, gives for any sufficiently large n

    M₀(z,U) = Fⁿ z = M₀(U,z)                                             (10)

with z free, as in [the open axes](paired-inputs.md#1-keeping-the-input-free). Take P as above for this n.

Join H M₀(P,U) and separately H M₀(U,P) to (9). Continue each to a finished forest with all indices normal and with its payloads literally λr.r A₁ … Aₙ′ at their respective positive arities. Such displays are available since the original field and all printed fields are positive. Here M₀ is a two-variable template and H is applied to its value. Mark the inserted normal-tagged call U on each side. Every surviving mark is a closed redex. **Outside payloads** every closed subterm of the finished body is normal. Indeed the generators are normal, the applied spine prefixes contain the locally bound a, and the indices are numerals. The outer λa itself is not a redex. Thus surviving marks are inside payloads, strictly inside children of the displayed r heads.

Cut at one common large d as in §3, obtaining the two readings H M₀(P,Fᵈ y) and H M₀(Fᵈ x,P). Each is β-equal to a forest with only these child positions changed, and hence at every closed filling still gives (9) by the independent edits. In the first version the cuts introduce no free a. To obtain **forward** paths to finished forests use confluence and continue along cofinal advances of the edited forests. These paths may introduce more fields. Every remaining supplied variable is still inside the displayed arguments of a positive payload. The same forward-path conclusion holds after taking p with Fᵈ p = P. We have proved this for the two substitutions y = p and x = p in

    B(x,y) = H M₀(Fᵈ x,Fᵈ y).

In particular B(x,p) and B(p,y) each give (9) on all closed fillings.

## 5. Combining the two substitutions

**Alignment.** A mask for x replaces arbitrary subterms with head the free variable x, including any number of arguments, by arbitrary terms. Specializing x is such a mask. We use the [pull](../formal/FrontierResearch/BohmView.lean#L112) and [push](../formal/FrontierResearch/Recurrence.lean#L115) rules for reductions. If the masked term reduces, reduce the original to match, allowing the mask to change. In the other direction an open reduction is matched by advancing the masked term. In the pull direction a step inside a hidden piece is ignored. A contraction at its boundary using an abstraction supplied by the mask is handled by hiding the enclosing x-headed application as well. Other steps act by substitution, which preserves the free head. In the push direction hidden x spines are inert at their heads and inner changes can be ignored. Use fresh binders throughout.

Pull both forward paths of §4 back to B(x,y), join the two open reducts and push their masks along this join. On the y-masked side advance again to a finished forest with the positive displays exposed, pulling this advance back through the mask and pushing on the other side. This gives a single open reduct R with

    y-mask of R = finished forest under λa, with x allowed in payloads,
    x-mask of R = reduct of the other displayed forest under λa.

All free y occurrences on the second side are still inside children of intact subterms

    a (λr.r A₁ … Aₙ)                   n > 0.                            (11)

The original subterm has rigid head a under the outside binder. It cannot supply a binder. The displayed prefix persists through copying and all surviving descendants retain this property. The analogous assertion holds for x in the first side.

Take a maximal subtree headed by either x or y in R. In the mask for the **other** variable, its head is still present at the same place. Hence the subtree is inside a child of (11) there. The whole path back through the head r, the λr and the application of a is already present in R. No ancestor can have been masked by maximality. A missing head in an operator sibling along the path would make the enclosing application headed by x or y, again contradicting maximality. Thus the same rigid prefix occurs in the first, finished forest. There it can only belong to an actual payload or be nested inside one. In the generator the arguments E(t,a),D(t,a) at a are variable-headed at free t. This accounts also for an occurrence in a child of a nested (11).

Consequently R agrees with the finished first forest outside the children in its designated payloads. The whole of each such payload is under **only** the outer binder a in the finished forest, so the new payloads have at most a,x,y free. Their children may depend on r. Thus in the second version every closed filling for x,y still gives the same label, by the independent edits and the first axis. Use y = U in (10), obtaining the result at b = d+n.

**Ordinary closed lists.** With only closed links a payload after the two changes need not be closed in a. For instance x (y a) loses a when either variable is the constant function returning I but retains a at x = y = I. Place this expression in one argument in (11). Hence allowing only closed changes in the proof above would be unsafe.

Take any closed fillings of R giving the usual label J[N] with N closed. In the score calculation use weight one on payloads having **no a-free reduct** and zero elsewhere. This is β-invariant by confluence. All printed ends and N have zero weight. The score of the edited forest is therefore a sum of nonnegative terms and must be zero. Each of its payloads has an a-free reduct. The specified positive arities persist. Change each payload to such a closed representative and then to the original in its block. This gives (9). In particular the same reasoning shows each individual payload loses a at the fillings x arbitrary closed, y = p.

Suppose X is periodic. Choose n and d above to be multiples of its period, and P = p = X. If X is a zero, loss of a in any term at y = X implies loss at free y, by marking that closed zero. For X a closed-list label the same assertion is exactly the [erasure lemma for applied marks](contractive-tails.md#closing-the-changed-payloads). That proof uses the normal variable-headed programs, with no condition on which equalities are listed. In brief, a surviving application of the label to V has in its reduct a strictly smaller reduct of V D(s) at fresh s in a retained recursive tail. Induction on the a-free target permits restoring the marked inputs inside that operand. Replacing the neutral D(s) by a fresh variable and cancelling or reabstracting gives the required loss in V. Merely assuming unsolvability would fail for λu.Ω.

It follows in these cases that every closed filling for x,y allows **all** payloads to lose a. Hence B(x,y) is constant on closed inputs and the same substitution y = U proves the assertion. This also explains why the distinction between open and closed payloads only concerns the general observer case.

**Remaining question.** Does agreement on erasing an arbitrary extra name transfer from a periodic point to all sufficiently deep inputs at finite count? More precisely, if C(X,a) has an a-free reduct at periodic X, must C(Fⁿ z,a) have one for some n, with z fresh? For fixed X the earlier [A142 erasure question](../research/approaches/A142.md) relates this issue to agreement between fixed points. Section 2 concerns loss of the input itself as the observer varies. It does not decide this question about an extra name in one fixed context.
