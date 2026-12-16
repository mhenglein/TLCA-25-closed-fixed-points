# Can a changing parameter shorten the return?

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7757121864) · [Checks](../reviews/driven-returns.md)

Work with finite untyped terms, equality by β alone, and all closed inputs including nonnormal ones. Write Fix(D) for the closed fixed classes, and B(D) for the intersection of the images of all finite powers of D on closed classes. These are the classes with predecessors of every finite depth. It matters that those predecessors may change when the depth increases.

Try to disprove a finite fixed count greater than one using the [comparison obstruction](replication-rate.md#4-comparison-costs). Adjoin a coordinate t with update D and just one fixed class u. Update a second coordinate by T t. The fixed count is **exactly** that of T u. A proper orbit of D could apply quite different programs in the second coordinate. Could it make arbitrarily long iterates on deep inputs reduce to the same small term there? A positive answer at an arbitrary operator with two fixed points would force infinitely many fixed classes by the obstruction at the pair operator.

* Under either of two conditions on D, any such short return already occurs with the **stationary** program T u, though possibly starting outside B(T u). One condition applies whenever the unique fixed point of D is unsolvable. For a canonical spelling of u, the replacement of the changing parameters preserves the exact endpoint after the pair projections have been expanded.
* If the fixed count is finite above one, this would force T u to have infinite fibres with unbounded finite predecessor depths. In particular finite-to-one programs, including the [injective lift](../research/claims/C010.md), cannot benefit in this way.
* The distinction between finite histories and a history through a member of B is real for closed operators. In §5 we exhibit one term S with literal arrivals from every depth and with **no immediate predecessor in B**. The operator has infinitely many fixed classes.

The [original count](../research/problem.md) remains open. The results are ordinary proofs.

## 1. Exact projection through a substitution

Let x be a free variable of a template L, possibly repeated or absent. If L[B/x] →* S, there is a reduction L →* R with the following property. Mark the outermost x-headed spines in R. These have form x A₁ … Aₛ with s ≥ 0. In R[B/x] reduce **only within each marked region**, independently, to get S literally. The marked regions may be under binders. Freshen binders throughout.

Here is a proof refining the [head mask](../formal/FrontierResearch/BohmView.lean#L34). Initially mark the replaced variables and keep an actual reduction inside each mark, starting with empty paths. Outside the marks replay a contraction in the template. If copies of a marked operand pass inside a mark of the body, first perform their saved reductions inside each copy, then do the old body reduction under the resulting substitution. This works also when the latter treatment duplicates or discards copies. Equivalently, through a binder contraction the hidden region on the open side keeps its x head, and on the filled side the path consists of the operand changes followed by substitution in the old path. Steps within a mark simply extend its path. A mark supplying the binder of a contraction enlarges to cover that application. In the template this appends one operand to an x head. Replay both sides inside the enlarged mark, then the contraction. Any x-headed application may likewise be treated as a whole mark by combining the reduction paths of its two children. Taking maximal regions gives the assertion. Thus an endpoint inside a mark actually reduces from the filled region including the recorded stack.

## 2. How far away is the input?

For a closed D write d(n) for the least depth of any free z in any reduct of H[Dⁿ z], where H is **any** finite context not otherwise containing z. Count one for a binder body or the right child of an application, zero for its left child. Allow other free parameters or close them by I. An empty minimum gives infinity. All uses of Dⁿ are nested applications, with D⁰ the identity on syntax.

**Superadditivity.** We have d(n+m) ≥ d(n)+d(m). Apply §1 with L = H[Dⁿ x] and B = Dᵐ z, x fresh. Any surviving z is inside a marked region starting at depth at least d(n) since the x at its head has exactly that depth. Within the region the endpoint reduces from a context of Dᵐ z. This costs at least d(m) further depth. Local variables free in the region are harmless. This proves the [bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7757207718), including infinite values.

For any n the following conditions are equivalent.

1. d(n) = 0.
2. Some closed H has H(Dⁿ z) →* z A₁ … Aₛ for fresh z.
3. Some closed H maps the image of Dⁿ onto **all** closed classes.
4. Some closed H hits both I and Ω there.

For the first equivalence abstract the context. For the second implication substitute λa₁ … aₛ.w with fresh w for z. This gives w by actual reduction, hence an open section, even when the A's contain z. For the last implication evaluate H(Dⁿ z) to weak head. Divergence persists at I's preimage and a binder persists at Ω's preimage. Neither is possible, so the head is z.

If d(b) > 0, any reduction H[Dⁿ t] →* S to size at most m for n ≥ bm lifts to H[Dⁿ z] →* S with z fresh. Use §1 once more. A marked region would start at depth ≥ m, impossible with at most m nodes counting variables, applications and binders. This works at **arbitrary t**. In particular for D with finite fixed count and even one unsolvable fixed point, [A131 §1](hidden-demand.md#1-results) excludes the head of item 2 for all sufficiently large powers, so the result applies.

## 3. An exact test using only head calls

Fix a forward-closed set C of allowed inputs, modulo β. Say **replacement holds** if for each m and all sufficiently large n the following implication holds for all contexts H, t in C and S of size at most m.

    H[Dⁿ t] →* S       implies       H[Dⁿ z] →* S,      z fresh.           (1)

**Criterion.** For each m the possible n in the following test must be bounded.

    H[Dⁿ t] →* S,        |S| ≤ m,        t ∈ C,
    H[Dⁿ z] →* z A₁ … Aₛ.                                                 (2)

Here s is arbitrary, including zero. Parameters are allowed in H. One may equivalently test closed contexts, changing m by at most a factor two by closing parameters with I.

Necessity follows by confluence at z. For sufficiency take b ≥ 1 strictly beyond the bound in (2) for m. We prove (1) for n ≥ b|S| and |S| ≤ m. Apply §1 with L = H[Dᵇ x] and B = Dⁿ⁻ᵇ t. A mask occupying the whole target would contradict (2) at b with input B, which belongs to C. Hence all marked regions give proper subterms Sᵢ. Each Sᵢ is reached from an expression in Dⁿ⁻ᵇ t by §1. Since n−b ≥ b|Sᵢ|, induction supplies exactly Sᵢ with t replaced by z. Replay the outer path on Dⁿ⁻ᵇ z and complete these separate reductions. This proves the [criterion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7757348975). In particular no comparison between different β-representatives of t is being made.

**Why the allowed inputs matter.** For a single t the [size-by-size argument can fail](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7757393878). Write π₁,π₂ here for the two binary selectors. Take

    t = π₂,         M = Ω N,          D x = λa b k.k (x I M) (Ω x).

Fix m = |Ω t|. Choose closed normal N so no term of size ≤ m converts to M with any number of trailing arguments. For closed targets this is possible by finiteness up to α, since the rigid Ω spine determines N by cancellation. For open targets use the same choice at size 2m and close with I. Reaching z through Dⁿ z for n ≥ 1 must expose z I M with possible extra arguments. The occurrence under Ω cannot lead a head computation. More explicitly, a weak head path reaching z must enter an innermost D z call and consume a,b,k, after which only the first operand of k can supply z at its head, with I and M still pending. At t this yields M with any extra arguments, excluding (2) at this size. Yet supplying Dⁿ z with I, M, then n−1 copies of π₁, then π₂ yields Ω z. Thus Ω t occurs at all heights without a corresponding open reduction. The example tests the quantitative step at this m, without the forward-closure requirement.

### The case of bounded erasure depths

Say an expression needs z if no reduct omits it. Write e(H) for the least i such that H[Dⁱ z] loses z, or infinity. Once it loses z this persists at every greater exponent. Suppose

* D has finitely many fixed classes, and
* the finite e(H) have a common upper bound over closed contexts H, as in [Erasing observations](erasing-observations.md#1-the-first-loss-can-be-tested-by-a-stack).

Then replacement holds on B(D). We give the details since the observer in (2) may give the same β-class at every closed input.

If (2) holds above the erasure bound, H[Dʲ z] needs z for all j, since a head z cannot vanish. For such H, [replication §§1–4](replication-rate.md#2-one-group-per-block-at-a-uniform-price) bounds n from the size of S. Here is the slight strengthening needed in its proof. Finiteness gives the collision there, hence a fixed p and template M with

    M(x,V) = Dᵖ x = M(V,x)

openly at a fixed V. In any complete block of p layers write K for the exterior, P for the remaining inner input, so P belongs to B(D). If both K[M(P,Dʲ y)] and K[M(Dʲ y,P)] could lose y, use a common j and write P = Dʲ a. Then K[M(Dʲ x,Dʲ y)] has a **closed reduct**, by perpendicularity. In detail, project the two paths with a at one variable back to open terms as in §1 and join. The two masks with closed endpoints persist along this join, advancing the endpoints by the [push lemma](../formal/FrontierResearch/Recurrence.lean#L122). At the common open term no free occurrence is possible. An outermost hidden head of either color would have to remain visible in the other reading, impossible at a closed term. This is the open conclusion behind [the two fillings](../formal/FrontierResearch/Recurrence.lean#L181). Set one variable to V. This contradicts persistent need, by the displayed axis at x and confluence.

Thus at least one order in every block needs y at all j. The simultaneous joins and cut argument of replication §2 give one disjoint live group per block, at a constant parallel cost a independent of H,n,t. In particular ⌊n/p⌋ ≤ |devᵃ(S)| by replication §4, where dev is one complete development of the redexes present. This is bounded in terms of m, as required. There is no change in the marking or cut arguments after the choice of order. The preceding argument about open need uses closed H. If parameters are present in (2), first close them by I, preserving the head z.

## 4. The second coordinate

Now let L,R be the two projections on Church pairs. Use literal syntax

    G = λp.⟨D(L p), T(L p)(R p)⟩,         F = T u.

Suppose D has exactly one fixed class u. A fixed point of G is necessarily a pair since it is an output. Its first entry equals u and its second is fixed by F. Conversely each such pair is fixed. Projection distinguishes different pairs. There is no η principle on general inputs. Agreement of F with another program at all closed inputs preserves this count and the action on classes.

Suppose D has replacement on B(D). In particular either sufficient case above works. Allow arbitrary closed P for which L P belongs to B(D), including P in B(G). Suppose for arbitrarily large n we have

    R(Gⁿ P) →* Sₙ,        |Sₙ| bounded.                                   (3)

Then there is a **single** closed S such that for arbitrarily large j and some closed v depending on j,

    Fʲ v →* S.                                                           (4)

In particular this will be a reduction for the literal F = T u. There is no automatic conclusion about the direction of the paths at a pointwise equal replacement.

**Proof.** Write t = L P, v₀ = R P and vᵢ₊₁ = T(Dⁱ t) vᵢ. The literal projected term in (3) reaches vₙ in a constant number a of parallel rounds. First contract all G wrappers inside out in one round. Keep L P and R P as written. All projections of actual pairs now reduce simultaneously in four rounds. In each round use parallel substitution from the children to the parent, reducing the projection wrapper, applying the pair to the selector, and consuming its two fields. Thus a = 5 suffices. The [parallel triangle](replication-rate.md#4-comparison-costs) gives vₙ →* devᵃ(Sₙ). Take a subsequence with common endpoint S by finiteness up to renaming. The same conclusion holds if a fixed budget on the small side was allowed in (3), adding it to a.

Take a common b for replacement at size |S|. For every index i ≥ b in the expression for vₙ the driver argument has the form Dᵇ(Dⁱ⁻ᵇ t) with the inner input still in B(D). Use (1) in the surrounding expression and fill the free variable by u. Repeat at the other indices, retaining exactly S each time. This yields (4) with j = n−b and v = v_b **for the spelling T(Dᵇ u)**. To pass to F, take a join of Dᵇ u and u, costing c parallel rounds from Dᵇ u. Advance all replaced slots to this join simultaneously. Their positions are disjoint, so the triangle gives (4) for F with the one new target devᶜ(S). For the canonical u = (λr.D(r r))(λr.D(r r)) we have u →* Dᵇ u, so c = 0 works. The pair input may depend on n. There is no assertion that v_b belongs to B(F).

### What would be required for a contradiction?

If F has two distinct fixed classes, (4) forces d(i) = 0 at every power of F, using §2 with F in place of D. Otherwise a sufficiently long reduction in (4) would lift to the same closed S at a free variable, making that power constant by substitution.

Suppose in addition the fixed count is finite. For every sufficiently large fixed h the fibre

    { y | Fʰ y = S }

contains classes of arbitrarily large **finite** predecessor depth. Indeed (4) for j ≥ h supplies y = Fʲ⁻ʰ v with Fʰ y →* S and depth at least j−h. None of these inputs belongs to B(F) at large h, by the [replication bound](replication-rate.md#4-comparison-costs) applied to the identity observer, which varies on every power by the two fixed points. Thus the fibre is infinite. In particular (3) is impossible at finite-to-one F under the stated hypotheses. The conclusion about the fibre only concerns the inputs just constructed. Other inputs in that fibre might belong to B(F).

For use in the original approach take P in B(G). Since projection R distinguishes two fixed pairs it varies at every power. With finite fixed count [replication](replication-rate.md) already rules out (3) at G. The point of the [stationary test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7757422720) is to see when a proposed construction of (3) would have to overcome the same obstruction at F itself. The proof also allows (3) with **only** the first input subject to the predecessor condition.

## 5. No deep predecessor despite arbitrarily long literal arrivals

This is a separate [example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7757513398) of (4). Put

    Step y = λa b.b y,             Start m = λa b.a m,          Stop = λa b.Ω,
    S = λc.c Stop.

Use Scott numerals with zero λz s.z and successor of m given by λz s.s m. For two parameters s,g use a recursive program W with the following unfolding, j a numeral.

    Wⱼ p →* p (λm.if m=j then s else g) (λz.z Wⱼ₊₁).

Use a self-application with formal parameters j,s,g,p. The test compares the numerals by matching their outer constructors, recurring on the two predecessors when both are successors. Use the result as a Church Boolean. This gives the indicated choices on numerals and no test hypothesis on malformed inputs. For the head argument below the step to the two operands of p is by weak head steps. At the next W a successor expression may still need reduction, but no test on it is forced before the two operands are passed. Concretely take the self-application of

    λw j s g p.p (λm.eq m j s g) (λz.z (w w (succ j) s g)).

Define a closed operator A by

    A y = λc.y W₀            at s = c Stop,     g = c (Step y).

All constructors can be inlined. Starting at Xₘ = λc.c (Start m), let U₀ = Xₘ and Uᵢ₊₁ = λc.c (Step Uᵢ). The walk Uᵢ W₀ reaches the first arm at counter i by peeling i Step fields. Thus A Uᵢ reduces to Uᵢ₊₁ for i < m, and A Uₘ reduces to S. In particular Aᵐ⁺¹ Xₘ →* S for every m, including zero. S is recurrent since its only redex restores Ω.

### Exhausting the possible preceding paths

We show **every closed t with A t = S has bounded predecessor depth**. No assumption that t or its predecessors were produced by the displayed encoding is needed.

1. If an image A w has body under c reaching a head c, that body has a first operand, equal either to Stop or to Step w. In fact c was supplied only in the rigid terms c Stop and c (Step w). Neither can supply a binder. Marking them through the reduction proves the assertion even with copying, erasure and extra arguments. The heads of the two constructors distinguish them, and Step recovers w by cancellation.
2. Suppose A y has head form λc.c P … and y = A w. Then y has head form λc.c (Step w) … . To see this, consider the open body of A w. A divergent weak head computation remains divergent upon supplying W₀ for c. A binder remains a binder since y has just the one operand in A y. Both outcomes contradict the assumed head form. The only remaining head is c, to which part 1 applies. Stop makes the following application of W₀ diverge, even with trailing arguments, so the digit must be Step w. By confluence the conclusion holds for every representative of y. In particular the first operand is determined up to β.
3. Start the deterministic head computation of t W₀ under c in A t, with the two options for y = t. It terminates at head c because A t = S. If t admits a chain of n predecessors, part 2 exhibits n successive Step fields, the first belonging to t and each next one belonging to the preceding term recovered from that field. Each costs at least one actual head contraction in this **same** computation. Indeed if a current term has the indicated head form, feeding Wⱼ first executes its head path with Wⱼ in place of the bound variable. The first operand p then has class Step w. In the W computation applying p to its two arms reaches the head of the second arm, with one argument of class w. This follows by evaluating p first on fresh names and then substituting the arms, using head factorization and cancellation. The second arm is λz.z Wⱼ₊₁. Its contraction continues on a representative of w with Wⱼ₊₁ as first operand. Any extra operands remain further down the stack. The same reasoning applies there. Each such transition consumes at least that last contraction. Thus the finite length bounds n.

In fact Uₘ has predecessor depth **exactly m**. All its Step fields have a unique preimage by part 1 and construction. Start m differs from both allowed constructors, so Xₘ has no predecessor. This proves that S belongs to B(A) but is outside A(B(A)), even allowing changes of representative. Each positive depth h admits predecessors of S of unbounded finite depth, by the U chains. Injectivity at the Step fields does not give injectivity at the terminal digit.

**Fixed count.** For every closed V the constant abstraction λc.V is fixed by an actual forward reduction. Application to I recovers V. Thus A has countably infinitely many fixed classes and the example imposes no finiteness conclusion.

**Remaining question.** Can a finite fixed count above one coexist with (4) on these unbounded finite histories? This would require both the fibres in §4 and access to the variable at every power. For an exception to the parameter replacement itself at a one-class driver, (2) would have to occur at a bounded size on deep inputs at unbounded n, with finite erasure depths greater than n.
