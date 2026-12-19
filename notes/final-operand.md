# Waiting for the last operand

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7860536984) · [First result and correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7860615723) · [Review](../reviews/final-operand.md)

In [the previous control](applied-operators.md#one-contraction-can-keep-opening-the-same-call), the same self-application can open indefinitely with its code still missing. Can the code be demanded first, and what would that buy in the negative schedule?

We give a different ordinary closed operator. It has one or two closed fixed classes under pure β, including all divergent solutions. For its display depth δ we obtain the following restriction, **without a promise on any of the terms being replaced**.

* Replace any finite number of disjoint subterms by β-equivalent terms in an arbitrary context. If the minimum depth increases by more than two, one changed component has a common reduct with a whole copy of a reduct of the protected call P inside it. This copy already costs at least the entire increase. **Every further reduct** of that common component still contains such a copy. There is also a particular occurrence where replacing the copy by a variable leaves that variable present without arguments somewhere in every reduct.
* In particular one cannot account for such a loss by waiting for arguments to supply the missing parts of every P. This includes open pieces under binders. If all pieces are being normalized, the maximum loss is **one**, attained even with just one substitution.

These are ordinary proofs. A [focused Lean check](../experiments/final-operand/replay.py) concerns the variable assertion. The remaining problem is whether the whole copies can actually be used at a minimizing exit through approved prints. We do not know whether the two fixed terms differ. [TLCA 25](../research/problem.md) remains **open**.

## 1. The call and the two traversals

Write I = λu.u, J = λu v.u v, C = λu v w.u w (v w), K = λu v.u. Use [the tagged list](meeting-prefix.md#1-a-tag-with-a-known-origin) with **one extra argument** e in both normal generators. For fresh local a and formal p,q put

    t₀ = λh.h I                          s(t) = λh.t h I
    G(t) = q p q e a t                   L(t,x,v) = p p q e a t (a x) v
    Bₑ[x] = λa.a e (L(t₀,x,G(t₀)))
    f = λp q e a t w v.p p q e a t (a V(t)) ((p p q e a (s(t)) w (G(s(t)))) v)
    g = λp q e a t.L(s(t),U₀(t),G(s(t))) G(t).

Substitution into a template always freshens its local binders. Use the normal front and back prints V,U₀ from §5. Install p=f, q=g before writing the next terms. All occurrences of e use the argument of the current field. There is no copy of the as yet undefined D in either generator.

Take the [forward compilation](../formal/FrontierResearch/Generator.lean#L52) R of the closed term λd.B_d[d d]. Encode

    (C I I I (K I I)) R

by its normal Church tree Q, with arguments for application, C, K, I in that order. Define

    H = λh u k q.q J I I I (q J C K I)
    D = λd.d H Q d                        P = D D
    B = B_D                               F = λx.B[x]
    A = λl v.B[l l v]                     S = A A I.

All syntax is finite. H,Q,D are in β-normal form. We have S →² B[S]. To see P →* B[P] distinguish its two halves L and R by subscripts for this paragraph only.

    D_L D_R → D_R H_L Q_L D_R → H_L H_R Q_R H_L Q_L D_R.                (1)

Each indicated redex is the only one available. Reduce the **operator of the last argument** to λd.B_d[d d] before supplying D_R. The all-I traversal returns its continuation and the second traversal gives the compiled term. The compiler reduces to the indicated lambda body even with d free. The final step gives B[P]. The tag and both halves of the next P thus come from the same original operand.

We use the [traversal argument](return-components.md#which-cuts-stop-the-program) for a precise reason. On the way to the first binder of this operator the head computation demands **every node** of H_L and Q_L. In the first traversal a leaf returns its argument and a fork J u v returns u v. On a continuation this visits u and v in order. This tests every application prefix of Q and all the supplied operators since there is a fork and all leaf kinds occur. In the second traversal C I I I (K I I) works as I on the remaining program, demanding all parts of J,C,K,I. The discarded argument at K has already been tested as syntax in the first traversal. The head prefixes in H and its four binders are required to reach these computations. No demand on H_R or Q_R is inferred from their use as the first two ignored arguments.

A **field** is finished as in [Nested cuts §1](nested-cuts.md#1-the-list-and-the-new-terminal), with its rigid head a D, the additional D at every stage and tail, and normalized indices. A display at depth d follows one wrapper a X in each of d nested finished fields and ends at literal P. This means a single forward reduction showing all the choices. At depth zero require just reduction to P. Let δ be the least such d, or ∞.

We specify the changes to the underlying list facts used below. A front block takes seven steps, a back block five. Through their partial applications the additional operand e is normal and is merely passed on, including into the raw programs. At a stage the operator spine now goes from seven arguments to one, then back to seven. At a tail its five steps give the child and suffix. The head of a nonempty tail cannot fire. Thus the [finished reading](delayed-register.md#3-shortest-depth) still follows by factoring a reduction to the prescribed arity, reducing the operands independently, and recurring on the smaller target pieces. Each original wrapper travels whole and once, all added payloads come from raw prints. These conclusions also hold at free e. One completes partial stages by the same cofinal waves, expanding each existing stage and terminal and extending full development in its operands. One canonical opening at P extends full development there, so any reduct of P can be completed through old choices to literal P again. In particular δ is finite on every reduct of P. None of them has a normal form, since the stage in B[P] has an endless head computation.

A **spelling** is a term convertible, keeping any extra names free, to a closed fixed term. It has a finished field reduct. In any finished presentation all payloads are again spellings, by joining to the literal field, retaining wrappers and using the fixedness of all raw prints (§5). The latter uses only positive fixedness proofs.

### Deciding a literal hit

On a spelling follow weak head reduction to the first binder. At each **one-operand** stop with an abstraction as operator compare the two parts with D,D. These stops suffice by [exact factorization](../formal/FrontierResearch/WeakHead.lean#L284). Test the normal targets by descending at binders and variable heads with the prescribed arities, running pending tests in parallel. Complete agreement gives actual reductions, any finite discrepancy rejects that stop.

An unresolved stop with no discrepancy would give disjoint missing subterms with no weak head forms under their local names, on the finite trees D,D. Substitution cannot unblock such a head computation since it never reaches an external variable. Missing the operator binder, its body or any earlier head prefix of (1) blocks the binder of the field. So does missing any part of H_L,Q_L by the traversal. The last d of the left body must supply the argument, since that argument appears verbatim as the tag in the decoded field and must reduce to the normal D. If the second half has any missing part, it cannot become this tag either. To see the latter even with a damaged right spine, a damaged head prevents the computation or the head reaches H_L, whose first three arguments are ignored. The final argument still has to give D. This excludes all holes and proves termination on the promise.

## 2. Internal work at one terminal

Use the [box convention](normal-inputs.md#1-a-projection-for-any-literal-target). A box □ is a unary constructor, allowing β inside but blocking an application of a boxed operator. Erasure strips all boxes. Put any number at any nodes of P.

**Correction.** A box at the root does not restrict internal work. Neither does a box on the **entire body of the left D**. Indeed

    (λd.□(d H Q d)) D → □(D H Q D).

These are the two exceptional sites. My initial test omitted the second one. If all boxes are exceptional, after the first step the term inside root boxes is an ordinary unboxed reduct of P. If the first step has not been taken, erasure gives P.

**Claim.** With at least one box elsewhere, the erasure of every internal reduct has a display through at most two old choices. For an internal normal form at most one suffices.

A blocked first redex leaves P on erasure. Otherwise ignore outer boxes after that contraction. Keep apart the operator of the last argument in (1) and the argument itself.

* If the operator cannot internally reach an unboxed binder, the last argument has stayed separate. Erase. The current operator joins λd.B_d[d d] by (1). Finish from the latter with d free. The old d d is neutral and remains intact. Supply the normal D and finish the exterior, obtaining a display at depth one. This applies even to work already done under the binders of the decoder.
* If the operator **can** reach such a binder, weak head reduction treating boxes as inert must succeed. The traversal excludes any box in H_L,Q_L. The operator occurrences on the two head spines must be unobstructed. Root boxes on D_R and boxes on the body or an operator prefix of D_R would block at D_R H_L Q_L. Thus any nonexceptional boxes are at the last d of the left body, inside or around H_R,Q_R, or at the last d of the right body. A box there in the right body passes a boxed argument to an ignored position.
* Hence a canonical internal path gives B_E[E E] with E the original decorated right D, also boxed at its root if the left last d was boxed. Here the tag is E, including in stage arguments. The decoder itself is unboxed and its forward reduction uses the last operand only at the very end. Join any given internal path to this one by internal confluence. The protected old wrapper survives. On erasure one can finish the exterior without touching its payload. If E has root boxes its application cannot fire. Otherwise at E E any box in H_R,Q_R now prevents supplying the next final operand, giving the preceding one-choice bound **inside** the field. The sole remaining case has boxes only at the last d of the right body. Now the second opening gives a root-boxed operand on the third call. This proves the bound of two.

In the successful case even the first canonical field has a stage with an endless internal head computation. Its normal front generator never consults the tag. By confluence there was no internal normal form. This proves the sharper assertion, also excluding the exceptional case for a normalization.

Both estimates are sharp for the prints below. A single barrier at the last d of the right body permits two canonical internal openings with erasure B²[P]. Its depth is two, since every fresh print starts with ten fields. For one choice, (λd.(□d) H Q d) D internally normalizes to (□D) H Q D. On erasure D H Q D cannot reduce back to P. The number of deterministic weak head steps to the first binder decreases by one at the first step of (1) and cannot increase under reduction. For the latter, induct on this number for arbitrary finite paths. With zero steps the binder stays. Otherwise all steps until the head step preserve that redex. Taking it first instead gives a path of residuals to the same result by substitution. Apply induction after this head step, also if one must append it to the given path. Thus the erasure here has depth exactly one.

## 3. Recovering a whole call before substitution

Consider a term with finitely many disjoint holes. Write W[M] and W[N] for inserting Mᵢ,Nᵢ at these sites with Mᵢ =β Nᵢ, holding the local names free in each comparison. No head or termination condition is imposed. Applications, copying and abstraction in the context are unrestricted.

**Theorem.** Suppose d = δ(W[M]) is finite and D₁ = δ(W[N]) > d+2. Then D₁ is finite. Given **any** open common reducts Rᵢ of the pairs, there is an index i and a reduct T of Rᵢ such that

1. In every reduct of T, including T, there is a subterm V in a position where it has no operand, with P →* V and δ(V) ≥ D₁−d. Thus each such reduct can be continued to one containing literal P.
2. One particular such occurrence in T gives T = A[V] with just this occurrence replaced in A[z]. For fresh z **every** reduct of A[z] has an occurrence of z with no operand.

Having no operand means that the occurrence is not the immediate left child of an application. In particular, the second assertion implies that z cannot be erased. The two assertions do not require a common path from T to all its reducts.

### The projection

Put boxes at all outside nodes, including the root of each inserted component, leaving the interiors plain. This prevents all internal work except in the components. Lift a shortest display of W[M] to the [mixed system](normal-inputs.md#crossing-an-edge) with internal steps and crossings

    (□ʲ(λx.u)) v ↝ □(u[x := □v])           (j ≥ 1).

Denote its endpoint by n. There is also an internal path to the boxed W[R]. By [the projection with a prescribed reduct](normal-inputs.md#keeping-an-arbitrary-common-reduct) we have

    boxed W[R] →* X ↝* Y ←* n,                                           (2)

with both straight arrows internal. Moreover **any** internal continuation X →* X′ can replace X, giving a corresponding internal Y →* Y′. The crossing part can use simultaneous crossings. They can be executed individually inside first, since any crossing at a root keeps its enclosing boxes during work in the pieces.

For clarity, projecting one internal parallel step over a crossing leaves an internal parallel step after it. Each inserted operand has a root box and the result has one too. This is the substitution square for crossings. To append an internal step to the given mixed path, extend X by its full internal development and do the same at Y. Full development commutes with these crossings since they cannot supply an unboxed binder across a boundary. The parallel triangle then covers the newly appended internal step. This is the [checked projection](../experiments/normal-inputs/trace.py) used here.

The selected terminal at n stays protected as an entire piece through the internal path to Y, with just internal work inside it. Indeed at each field the old wrapper has permanent variable head and the field cannot be applied. In a partial stage the original wrapper is kept once in the remaining body or as an operand, as is seen by going through the seven front binders. The tail rules do not consume it. One can erase and finish the exterior without reducing this payload. The same applies at Y′.

Erasure gives a path from W[N] to the erasure of Y. Hence the terminal cannot have any nonexceptional box at n, by §2. It also cannot still be unopened at Y. Therefore at Y we find inside root boxes a **plain** closed V reached from P, in the selected terminal position. Completing the exterior gives

    D₁ ≤ d + δ(V) < ∞.

This is true for Y′ as well. No bound on the inside paths is needed.

### Back to a single component

In a crossing result any box-free subtree comes from the **same whole subtree** before the step. In the new body it cannot straddle a substituted operand, because the inserted operand has a box. Inside the operand the substitution copied it intact. No larger box-free subtree can straddle the whole change, because of the result box. This applies to a closed subtree literally, up to renaming bound variables. Further, if the indicated subtree in the result has no operand, the occurrence thus found in the source has none. An application of the occurrence could only lose the argument by firing, which does not transmit the original operator as a whole by this tracing rule.

Apply this to Y′ and pull back through crossings to X′. Its plain V cannot be an exterior node and cannot cross the root of a component. All exterior applications have boxed operators and even the exterior binders were boxed. Since the components at X are further reducts of the Rᵢ and continue independently, one fixed component T works in **every** further reduct. If each had a reduct lacking all the stated copies, take them simultaneously, contradicting the conclusion for X′. One can choose the index in this argument among the contributors at X by the more precise tracing below.

### Keeping one occurrence

In fact fix the trace at Y of the indicated plain V and its pullback to X, in component i. Use a fresh variable z **at that single site**, and in replaying the crossing path allow an auxiliary step restoring V for any chosen z. These restorations are only a tool for following occurrences. They are not β steps.

The path replays to a term with z at the selected terminal. If another copy is required as an operator, restore it there. No crossing can take place inside a plain V. Along the trace to the selected occurrence only whole copies were used. Restore all other copies at the end. The result is Y with the chosen V changed to z.

Crossings and restorations both project past an internal step on the marked input, giving an internal reduction on the marked output. For restorations this is immediate by retaining the inserted term and restoring at the residual sites, including at zero or many sites after substitution. V is closed. At every reduct on the output side the selected z stays without operands by the old wrapper argument. At depth zero it is just the terminal inside any root boxes.

If all occurrences of z have an operand, each crossing and each restoration preserves that property. For a crossing use substitution in the body. An occurrence within the substituted argument already had its operand there. An occurrence at the head of an application in the body keeps that application. The new boxes supply no z. The [Lean check of this implication](../experiments/final-operand/replay.py) includes the case where a different copy must first be restored for the crossing itself.

Consequently every internal reduct of the marked X has a bare occurrence of z. Only component i has z and outside work is blocked. This proves assertion 2 for that component. To see assertion 1 with the **same i**, give the whole chosen V a private mark instead of replacing it by z. Follow all copies, retaining the mark around their changing contents for steps inside, and dropping it on consumption of a marked operator. In each substitution square for (2) marks are copied with the indicated terms. In particular a crossing that uses a marked abstraction as operator drops that mark on both paths, and a crossing or internal step in its body retains the mark at its root until use. Thus the protected occurrence in Y remains a marked reduct of V on the path to Y′. Its pullback is still in i. Equivalently, when following the crossings backwards, the occurrence thus obtained descends on the internal side from the original site. In the operand case it is a surviving copy, in the body case a surviving subterm, and the case meeting the substitution boundary is excluded by the box. The erasure bound applies again at Y′. This gives assertion 1 without changing the index.

## 4. Two consequences and their limits

**Normalizing.** If the Mᵢ have normal forms and these are used as the Nᵢ then

    δ(W[N]) ≤ δ(W[M]) + 1.

Indeed in (2) take R = N. The internal normal form on this side gives another internal normal form by crossings alone. Now use §2 on the selected terminal. For sharpness take

    M(y) = (λd.y d H Q d) D       →       N(y) = y D H Q D.

In the context supplying I to y, the first expression reaches P by reducing I d under the binder. The second must take the identity step before any other work, giving D H Q D of depth one. To implement actual insertion under a binder use (λy.[–]) I. On the second side no work is possible before supplying y.

**Applying open programs.** For arbitrary simultaneous substitutions using the **same substitution on both members of each pair**, even if the ambient terms also use those arguments, a loss greater than two still forces the whole-copy test at a pair **before** substitution. To check this directly for already substituted expressions, insert boxed arguments at their variable sites, decorating each of their nodes with a box. This is the [open projection](normal-inputs.md#keeping-an-arbitrary-common-reduct). Internal steps are exactly steps in the open terms with these arguments plugged, since an argument is internally normal and cannot supply a binder across its box. Open common reductions give (2) after plugging. Any recovered plain V misses the substituted pieces entirely. The variable argument in §3 applies to the open component, since its reductions can all be replayed with the boxed substitution. In particular an arbitrarily complicated closed argument supplying the missing code is insufficient when *all* open common components can always be reduced to avoid the copies.

This test does allow whole calls in storage. For example, in Z(v) = T T v with T = λt v.B[t t v], use v = P or a reduct of P. The path Z(v) →² B[Z(v)] retains it in the last argument. There is no test on the contents of this argument in order to open another field. Any reduct of Z(v) can be continued to a presentation still storing such an argument, by completing from the prescribed openings. This supplies no display at that argument. Section 5 gives the stronger depth calculation for this example.

## 5. Installing the schedule and checking all solutions

Here are the details of the transfer to one closed operator. Follow [the effective installation](nested-cuts.md#5-a-computable-test-for-the-threshold). At a front or back address use the raw expression

    Bₑ¹⁰[(t I T p q e t) I]

with that side's normal T. The ten templates use free p,q,e. There are two instructions per index j. The back always takes x=S. The front takes a closed x with the finite evidence below, using S on failure. Each instruction has padding N ≥ j+10, also at least the parallel length b₀ of its supplied right restriction when present. At a numeral, t I T p q e t reduces to the normal code λi.Ŷ, in which Y=Bᴺ[x] and the translation of u v is i û v̂. The final I restores Y in two parallel rounds. In constructing T one can ignore the extra argument e, using the same index program and protection of applications by t I as in the cited installation. With an integer for the address program one can write down both generators, H,Q,D,P,F and S without running the program. The recursion theorem supplies that index for the finite trace reader. In particular the syntax of Q includes the reader, and no copy of Q itself has to be written into that reader.

An approved input requires a positive fixedness proof with actual paths

    a₁ : x →* E[U] ←* B[x],                b₁ : x →* U

to a finished field, specifying the original wrapper on the right and its restriction b₁. Raw prints are fixed and equal to the indicated x by the decoding and the positive proofs alone. At a given index, front expansion with the old back payload and back expansion with the old front payload meet. Both computations carry the identical extra D. As in [the link proof](delayed-register.md#1-no-extra-stage-argument) this gives equality under B of the two raw endpoints, hence equality to S of each printed x by fixedness.

Also require the [finite negative walk](meeting-prefix.md#2-finite-data-and-repeated-choices) with m = 2. For clarity, compare a₁ with b₁ followed by the continuation accumulated so far, finishing at a common labelled field. Continue by the actual reduction inside the indicated old wrapper. Starting at U with the identity continuation, take the first two nested splits. Give U distinct initial preorder numbers. Bound the contracted binder word sizes on this path with the ordered history rules there by K₀ ≥ 1. Compute M as the greatest right-edge depth at any reduct of U by at most 2K₀ individual steps. Replay through M choices at the earlier payloads of the indicated wrappers, testing for **no** reduction to P at every input including the first and the last. The head factorizations, completions with additive labels and root tests are finite evidence. One can include M in the padding. Enumerate all finite submissions by the front addresses.

* **Coverage.** A closed fixed x outside P gives the positive proof by joining to B[x] and finishing. All later indicated inputs equal U openly, since each reduces to a reduct of U. Section 1 decides the root tests, and any hit would imply x =β P. Thus such an x is submitted successfully and equals S. Both proposed answers are fixed, so the unrestricted count is two if they differ, one otherwise.
* **The repeated choice.** Write α for the infinite route at x obtained by using a₁ to choose U and continuing there with the transport of α along b₁. The [prefix argument](meeting-prefix.md#3-proof-of-the-prefix-bound) still excludes a display on α, continued through old choices at P. Here are the checks on that use. Early stops at stages and tails now use seven and five operands. The extra normal operand needs no factoring of its own once installed. The [early descent](nested-cuts.md#4-all-earlier-operands-at-once) retains the chosen wrapper by its mark. At an old choice the [marked-wrapper projection](labelled-cut.md#2-direction-of-the-cut-comparison) gives zero loss. The exterior normalization uses no step inside that early wrapper. The common mark must already belong to the competing wrapper, so its payload is reached from the early input itself with residual agreement along the specified path. Before its exposure the required steps at a stage or tail have no abstraction reduct on that spine, so cannot hit the lone redex at the terminal, which has a binder reduct. At the other early stops the normalizations now cost at most one in total by §4. Thus the d ≤ M exclusion and the residual agreement along the walk apply unchanged.

For larger depths one needs the two binder words and the surviving operand edge in the prefix argument. Here the **first two steps** in (1) suffice. They contract the left D and the copy of the right D supplied at the first d. If fewer occur in the projection of the two splits, finish the display with at most one extra old choice by (1), retaining the canonical route. This is exactly the small-opening case of that argument. Otherwise the two binder words are bounded by K₀. The [operand lemma](splitting-heads.md#getting-an-old-operand-edge) brings the display through a reduct of U in at most 2K₀ steps with the D D operand edge traced intact. To read the interval, use the canonical path with the final D held aside during decoding. At the next field the exposed tag goes back to that D via the second d of d d. The unit width on the new old wrapper returns to the edge supplying the final D and then to the original right edge of P in (1). The shorter and longer routes in the cited comparison thus give width one and zero on this edge, respectively. The same noncrossing bound yields d ≤ M, a contradiction. This checks the two terminal-dependent steps of the prefix proof. Only coverage was needed for the upper bound.

### What a merger would require

Let h be the minimum δ on raw prints and L the minimum N+δ(x) over instructions, allowing ∞. Then

    L+8 ≤ h ≤ L+10,                δ(S) = 1+h.                             (3)

For the upper bound follow old choices after decoding. At a finite minimum h all ten initial choices must be old, since a fresh one costs at least 1+h. Normalize the code before the final I by §4, at cost one. The two further parallel rounds cost at most **one together**. Project them over the display. Inside the protected terminal the only possible changes in two rounds are an initial segment of (1), which can be finished in one old choice. Thus Y has depth at most h−8. Again all N choices must be old, giving (3). S cannot reach P at the root. Before its first binder the final argument is I, which cannot reach D. The only original choice returns S and every raw print can be introduced. This proves the other equality. For Z(v) of §4 the same calculation gives δ(Z(v)) = 1+h. Even with an arbitrary last argument the operator T T reduces to a term with two initial binders and cannot become D. Zero or one step on the head spine leaves that final argument pending, and the second head step exposes the field.

A merger is equivalent to finite h. A comparison of S with P gives a display from S by cofinality. Conversely every slot in every finished field from S represents S by the reading and the link calculation, so a display gives S =β P.

Assume a merger and take a minimizing instruction with L = N+d, d = δ(x). It cannot be a default by (3). For a shortest display let k be the common prefix length with α. As in [Release balance §2](release-balance.md#2-what-happens-after-a-shared-prefix), k < d since h > b₀+3. Indeed transporting the route along b₁, inserting the indicated wrapper and transporting back gives a route of depth at most d+b₀+1 which diverges there. If k ≥ d, one route can prescribe the single-slot canonical field there. Mark that slot at its early stop. The other route must then reach a fresh raw through a field normalization costing at most one, contradicting the lower bound on h.

In any prescribed k+1 successive comparisons along α, at the last field there is an **already present** alternative with early input W and prescribed value Z such that

    W →* Z,            δ(W) ≤ d−k−1,             δ(Z) ≥ h ≥ N+d+8.          (4)

This is the [early alternative argument](terminal-forks.md#5-the-alternative-actually-reached-at-a-first-disagreement) before any endpoint size estimate. The k shared choices give zero-loss descent. Mark every wrapper at the last early stops. A fresh choice would pay at least h after a normalization costing at most one. The prescribed mark is excluded by disagreement. A different old mark gives the early depth without loss, and its later value comes from a raw by the right arm and the repeated squares.

Hence **any** explanation of this change by simultaneous β-equivalent pieces, even with applications to arbitrarily complicated arguments, must have a common component as in §3 with

    δ(V) ≥ N+k+9.

One may have the starting instance reduce to W and Z reduce to the final instance. Prepending and appending only strengthen the required difference. By comparison the change from P to Bʲ[P] inside Z(–) of §4 meets the whole-copy condition at any j up to 1+h, but cannot change the depth of the result. The storage example is a negative control for sufficiency.

**Next question.** Can a whole copy essential in the sense of §3 be followed to a *usable* position in the original finite comparison, before its repetitions? An arbitrary retained last argument does not suffice. The estimates above neither force a usable position nor rule it out. In particular they leave h = ∞ undecided.
