# Unlisted returns can also be isolated

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7813495622) · [Program](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7813638062) · [Period and bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7813760343) · [Review](../reviews/return-components.md)

**There is a closed injection F with infinitely many unlisted cycles of each positive least period m such that no nonconstant closed program into the intersection of all iterated images hits any point of those cycles.** At every m the same F also admits a closed injection of the entire closed β quotient into other unlisted cycles of least period m.

Thus a proof of an unlisted return does not always allow a change preserving the period and giving a varying family through that solution. This holds even for returns by literal forward reduction, with one initial redex and a single old input position. Compare the [earlier isolation theorem](closed-images.md), which required the hit to be on the printed list. The alternatives here include all nonnormal inputs and programs whose values are periodic with unbounded periods.

We give the program, an exact finite cutoff at its literal spelling and a proof of least period. A [Lean stdin test](../reviews/return-components.md#reproduction) checks the forward return for any closed operator. Isolation, separation and counting are ordinary proofs. The example has countably infinitely many fixed classes. [TLCA 25](../research/problem.md) remains open.

## 1. A return that reads every part of its code

Use pure β on finite untyped terms. Write

    I = λx.x,    J = λx y.x y,    S = λx y z.x z (y z),    K = λx y.x.

For any closed G use the [compiler](../formal/FrontierResearch/Generator.lean#L52) to obtain an SKI expression R reducing **forward** to G. Form the expression

    (S I I I (K I I)) R.

Let Q be its normal Church tree λj s k i.M. Use s,k,i at the leaves and j A B at a node with encoded children A,B. For h ≥ 1 put

    T = λd q.q J I I I (q J S K I (d I d q)),
    D = λb.b … b T,                      h copies of b, associated left
    X = D I D Q.

The first h+1 head steps are compulsory serial rounds to T D Q. Indeed D,I,Q,T are normal, the initial redex D I is alone, and after it there is just the leftmost identity redex until T is exposed. Two more steps give

    Q J I I I (Q J S K I X).

The all-I traversal returns its continuation. The other decodes to G applied to X, leaving X untouched. Thus X →* G X. Later we use G = λx.Fᵐ[x] with literal templates and get X →* Fᵐ[X]. The first traversal is needed in the argument even when G itself ignores an operand.

### Which cuts stop the program?

Replace disjoint subterms anywhere in X by masks with head a free letter z, with any number of operands. Fill z by a **closed zero**, a term having no abstraction reduct. The masks cannot supply binders. The following also works with z free. On ordinary weak-head steps follow the intact calculation up to the first demand for a masked part. A masked node on the operator spine blocks there. Substitution just propagates the masks and may change their operands.

1. In the all-I traversal any encoded subtree returns control to a further argument w. At a leaf it acts as I. At a fork J A B w gives A B w, so it traverses A then B. This induction visits every node of the code including its binders and the left prefixes of the applications. The expression contains a fork and all three kinds of leaves. Thus the traversal also demands every node of J and of all three supplied identities.
2. In the second traversal the prefix S I I I (K I I) acts as I by head reduction on a further argument. Indeed S I I I gives I I applied to I I, then the K term gives I. This forces all nodes of the supplied J,S,K,I. The identity from K I I is used as an operator. The rest of the tree is intact by the first traversal. This calculation works directly on Church syntax. At each visited fork J simply supplies the two children to application.

3. It follows that either the masked call has no abstraction reduct or it reduces to G applied to the next call. The latter is the possibly masked d I d q of the active T with its two operands substituted. In fact after the prefix the head calculation reaches the remaining encoded R with the continuation argument still pending. This remaining term reduces forward to G by the [decoder](../formal/FrontierResearch/Generator.lean#L70). Before that point, a neutral blockage rules out every binder reduct by weak-head factorization. The only possible untested parts in a successful activation are the recursive subexpression of the active T and the second D supplied as data.
4. Four successful activations force **all** parts of the starting X intact. The application spine, I, active D outside its recursive subexpression and Q are tested immediately. In d I d q the spine, first d, I and q are required at the next activation. Its second d supplies the operator one activation later. Apply this reasoning to the second D too. It first becomes active at activation two, so its own second d is required at activation four. This accounts also for cuts replacing a whole subexpression rather than one of its letters.

In step 3 a caller with a blocked recursive subexpression can still deliver the current G layer. The conclusion about the next activation concerns the next call **on its own**, before applying the exterior G.

## 2. Exact depth at the starting expression

Use either schedule of [Moving phase §1](moving-phase.md#1-two-schedules), including the original decoder. The properties used here are as follows.

* F[x] is the displayed list abstraction L(⟨0,x⟩). It is injective on closed β-classes. Its finite set of names consists of p and all Xᵢ in that construction, with F permuting them. A class outside this set is **unlisted**. All printed tag-0 packets have a named second field. These properties suffice independently of the survival of any proposed swap.
* An initial packet carries its old input once through expansions under the binder a, in a wrapper a ⟨0,x⟩. Two unlisted old inputs must meet at coincident positions in a comparison of layers. In particular both budgets project through that position by the [unlisted alignment argument](moving-phase.md#aligning-one-layer-without-changing-the-endpoint).

Take X of §1 for G = λx.Fᵐ[x], m ≥ 1. Suppose X is unlisted. For j ≥ 0 put X(j) = Fʲ[X]. Measure d(A,B) by the least number of parallel β rounds from A to a common reduct with B, with the B path unrestricted. Each round contracts any subset of the initial redexes inside first.

**Bound.** Suppose Y(z) varies on closed inputs, Y(t) = X(j) at any closed t, and for each closed zero c some closed w satisfies Y(c) = Fⁿ[w]. Then

    n ≤ j + m ⌊d(X(j),Y(t))/(h+2)⌋ + 3m.                                         (1)

In particular no such varying family with values in every image can hit any phase. The hypothesis allows independently chosen preimages for each input and depth.

**Zero cost first.** Consider any masked copy of X as in §1, at any zero filling, with at least one cut. It cannot lie in the image of F^{3m+1}. Indeed step 4 says one of the first four calls blocks. Thus the value is F^{am}[v] for some a ≤ 3 and v with no binder reduct. Cancel am layers by injectivity to get a contradiction, since every positive image consists of classes having binder reducts. If there are ambient names and the value is convertible to a closed term, first close the ambient names arbitrarily. A neutral mask at a zero stays blocked.

**Sharpness.** In the operand D only, change d I d q to d I (z d) q. The input I restores X by reduction. With this changed operand denoted by D′, the next calls after the initial one are

    D′ I D′ Q,          D′ I (z D′) Q,          (z D′) I (z (z D′)) Q.

These three transitions each deliver m layers with z free. At Ω = (λv.v v)(λv.v v) the last call is a zero. Hence at I and Ω the values differ, and prefixing j layers realizes equality in (1) at d = 0.

## 3. The cost of reaching that expression

Take a common reduct with the minimum r = d(X(j),Y(t)) on the X(j) arm. Use r full development waves starting from X(j). Each wave advances the existing list forests by the [cofinal expansion](finite-without-return.md#cofinal-finite-forests), developing all data except the selected pending X at the end of the chain. At X use h+1 waves for the h+1 single compulsory steps to T D Q. In the next wave contract T D and complete the path of §1 to Fᵐ[X]. This extends full development since T D was the only initial redex. Repeat at the new literal X. Outside the chain one may finish prints to their pairs or leave them pending. A wave extends full development of the whole term by independence inside the old wrappers. Hence by the parallel triangle the endpoint can be reached from the common reduct. It has exactly j + m ⌊r/(h+2)⌋ layers along the selected chain and ends at X or one of its stops up to T D Q. The same four-activation check applies at every such stop. The remaining identities on the spine are all demanded, then T is the active body and D the operand. Any cut covering a whole application on that prefix blocks the computation.

Lift the path from Y(t) to that endpoint to a reduction with z free, as in [Closed images §2](closed-images.md#2-selecting-a-predecessor). The endpoint is the same except for disjoint masks covering all occurrences of z. Each mask reduces on filling t to the concrete part it replaces. One keeps whole copies of t together, absorbing any application using the copy as operator into its mask. We show that, while image depth remains, **the original chain in that tree** can be followed.

At a layer of this chain take the restored expression A(z) at the layer, with A(c) in im Fᵈ for each zero c and d positive. Equalities can keep ambient names free, and image membership means having a closed representative in the image. At t the original packet has unlisted second field.

* Finish a comparison of A(c) with an F layer on the other side. By [the exterior induction](closed-images.md#4-what-can-be-damaged-outside-a-packet), the given old wrapper cannot be lost or hidden by a mask. That induction up to the retention of the wrapper uses only the normal generators and the spine indices. In particular y and the suffix variable of an active front cannot be replaced by neutral holes, and terminal expansions cannot remove an old stage. No inspection of newly generated prints on the masked side is needed here.
* The old wrapper must meet a pair on the genuine F side up to conversion, since every packet there reduces to a pair. At a zero a cut at the pair binder, bound head or an application on that spine would prevent this. Nor can a damaged normal tag give one of the normal tags. Thus there is an actual field V(z) in the lifted source at the original position. At t it reduces to the next concrete subtree. At c either it agrees with a named value, if matched to a print, or the other side used the original packet, giving

      ∃ closed w,     A(c) = Fᵈ[w]     and     V(c) = Fᵈ⁻¹[w].             (2)

  This uses the actual position of the selected wrapper, independently of other slots. At an unfinished print use the pair to which it is convertible.
* The finite set of named equalities and (2) form a computably enumerable β-invariant cover of the zeros. By [finite avoidance](one-context.md#1-a-local-test-equivalent-to-both-laws) one predicate holds on every closed input. Indeed, if each has a miss, a wait for the first proof on itself returns the corresponding miss, also returning Ω on evidence of a binder. Both outcomes are impossible. Here V(t) is unlisted, excluding all named predicates. Hence (2) holds everywhere. In particular V varies if A does, and the depth hypothesis descends by one.

If n exceeds the right-hand side of (1) we therefore reach the masked pending call with a varying field and at least 3m+1 remaining layers. Variation requires a mask, contradicting §2. This proves the bound. The direction of this comparison differs from the one at a named hit. There we had to find some incoming action, which could have prompted a change to the actual dispatcher. Here the unlisted chain is already present.

## 4. Actual unlisted cycles at every period

Fix the [rate schedule](moving-phase.md#3-protecting-all-the-cycles-by-a-rate-test) at threshold B ≥ 2. Keep this one operator throughout. For each m ≥ 1 we may take all sufficiently large h in §1.

### Unlistedness

Use b as in that schedule, the uniform cost from the first packet binder to the designated packet spelling for matching a print. For a release this retains the guarded evaluator on q in the spelling, with the cost of reaching q itself charged separately. Take

    R = h/m > B+b+1.

Here R is a number, independent of the combinatory code. Suppose there is a hit. Minimize

    d(X(j),Y) + j R

over 0 ≤ j < m and Y a literal name or a release spelling of the second field, restricting to finite values. A minimum exists by the fixed denominator. Use the [block argument](moving-phase.md#the-rate-schedule-misses-them-all-at-large-h). We give the details distinguishing the two arms.

For a release spelling there is a cyclic block of steps from Y to F[Y′]. Every nonempty prefix of length u has sum of directed costs less than uB. Indeed the spelling is F^{r−1}[D_q] and the last step absorbs both decoding and the repeated return proof with sum below rB. At a name or p use its literal label without taking a step. Changing the opposing term by a step adds at most the cost of that step to the X budget by a parallel rectangle.

Compare the old tag-0 packet on the X side. At j = 0 the opposite term is an abstraction. Before reaching any binder the X path must complete at least h serial rounds, leaving the literal program at that stop, with no side reductions possible. Advance that left source to Fᵐ[X] at no further cost **on the left** by a rectangle, since the other budget is unrestricted. Hence on taking the old field the index decreases by one modulo m, paying for the wrap by h. The weighted saving at each step is R.

If the opposing packet is old at F[Y′], the fields compare with no extra cost. At a name or p the initial tags differ, so only a print is possible. A print on the right adds at most 1+b on the left by the [forced prefix estimate](moving-phase.md#2-which-collisions-are-possible) and gives another name or release spelling. Thus a print contradicts the minimum even after any prefix costs. A whole block without a print returns to the starting release spelling and also contradicts the minimum. This proves unlistedness.

### Exact period

There is a constant c depending on the fixed m and F but **independent of h**. For the head computation from X to its first binder, c bounds the subsequent rounds needed to reach Fᵐ[X]. To see this, after the two substitutions in T D Q replace the recursive argument by a fresh v. The expression Q J I I I (Q J S K I v) reduces forward to Fᵐ[v]. Exact weak-head factorization to that literal endpoint gives a path from its first binder. No head step can require v since a free v would stop the computation. Substitute X in this finite second path. The h-dependent part now occurs only as a filling and takes no steps. Choose h > c as well.

If X = Fʳ[X] for some 0 < r < m, minimize the **sum of both parallel prices** of a join over all such r. The common endpoint is a binder. Use the compulsory h steps on the X side, then [factor to the first binder with the residual budget](../formal/FrontierResearch/Directed/Budget.lean#L84). Advance to Fᵐ[X] by the preceding path, costing at most c on the opposite side by a rectangle. Project both arms through r coincident old wrappers, all unlisted, with no cost increase. This gives a join of F^{m−r}[X] with X at smaller total price, impossible. Thus the least period is m, including m = 1 by the given return.

### Infinitely many orbits

For positive n the same serial cost and unlisted projection on one arm give

    n h ≤ d(X,F^{nm}[X]) ≤ n e_h,

where e_h is the finite cost of the literal return in §1. For the lower bound repeat the h deduction, free advance and projection through m old positions, n times. The upper bound follows by successive returns. Choose the next h larger than all preceding e_h. Different choices cannot share an orbit. Indeed if X′ = Fʲ[X], a fixed pair of comparisons in both directions, and applying Fʲ to the upper estimate for X, give an upper bound n e_h plus a constant for X′. This contradicts the new lower bound as n grows. The [two-delay injection](moving-phase.md#5-exact-periods-and-two-exact-rates) at the same m avoids every one of these orbits by (1), since it varies and takes only periodic values.

## 5. Can this distinguish one fixed class?

The same conclusion applies to a much simpler operator, F[x] = λs.s x, without any list. It is a closed injection. Every layer has a literal inherited child. At (2) the zero filling must allow the displayed binder and its variable head, so masks can occur only in the argument. Equality on zeros lifts by the same avoidance argument. The least-period proof uses the rigid head to strip layers. No print estimate is needed. The [experiment](../experiments/return-components/trace.py) uses this example.

For the full fixed-proof schedule the m = 1 construction necessarily equals p. At other periods the condition that X is unlisted still needs proof. The rate schedule provides the isolation phenomenon while leaving other solutions in abundance. In particular, collision of variants of a fixedness proof cannot be assumed to yield open access to an arbitrary unlisted point, even though that point has a forward return with a unique old position. This limits one possible use of [reconstruction on proof components](proof-components.md#1-what-can-be-changed). The theorem does not assert that all components are ground.

The next question is a test on **syntax**. At m = 1 with an unlisted X as above, can one recognize inequality to X by positive search on arbitrary fixed inputs given a proof of fixedness? Equality is already recognizable. Isolation from closed programs does not supply this classifier. Even a classifier for the given F would still need a preservation argument on changing the very list of released points.
