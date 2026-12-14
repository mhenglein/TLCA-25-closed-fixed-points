# A fastest fixed class and three candidates for a third solution

14 December 2026 · [Issue 138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7695089905) · [Lean](../formal/FrontierResearch/FastestPoint/Main.lean) · [Checks](../reviews/A107.md)

## 1. A necessary condition on the whole list

Use pure β on finite terms and the [A106 conventions](visible-recursion.md#1-two-tests-for-infinity). All solutions, fillings and observers are closed. Write t(M,v) for the minimum number of parallel rounds needed to display a finite [C004 view](../research/claims/C004.md), with value ∞ if impossible. A hole costs zero.

Say X is **at least as fast as Y** if there is a constant b such that

    t(H X,v) ≤ t(H Y,v) + b                         for every H,v.       (1)

This is a preorder and respects β-classes. A conversion of the input changes the time by at most a constant independent of H,v, using the parallel diamond to transfer the view through a common reduct. The constant in (1) may depend on X and Y. Write D₁ for the intersection of all finite images of F and D₂ for the intersection of all Fⁿ(D₁). In particular all periodic points lie in D₂. Call a term fast for F if it satisfies (1) against every Y in D₂, allowing a different b for each Y.

**If F has finitely many closed fixed classes, one of them is fast for F.** In fact any repeated class of the explicit [C012 sequence](../formal/FrontierResearch/Probes.lean#L261) is fast, with no finiteness hypothesis. This gives three consequences.

* If each fixed point fails (1) against some point of D₂, all C012 probes are different. F has countably infinitely many fixed classes.
* Given any list of m terms failing the test, **every m+1 consecutive probes contain a fixed point outside the list**. Each listed term represents at most one index. Repetitions in the list do no harm.
* Suppose X,Y are fixed and each falls arbitrarily far behind the other, allowing different tests in the two directions. Then every three consecutive probes include a third fixed class. If X,Y exhaust the solutions and X fails (1) against Y, all but at most one index give Y.

These are [Main.noFast, outside, third and remaining](../formal/FrontierResearch/FastestPoint/Main.lean). The finite lists need extra hypotheses on the terms supplied. The argument does not locate a new index effectively or give a general selector as in [A048](../research/approaches/A048.md).

The argument also strengthens [A106](visible-recursion.md). Suppose F has finitely many fixed classes. For each Z in D₂ and each positive integer h there exists b such that

    t(H Z,v) ≤ p,    p+b ≤ h k     ⇒     t(H(Fᵏ U),v) ≤ p+b              (2)

for every H,v,p,k,U. In A106 the right side only asserted eventual observation. The improvement comes from an exact statement about parallel reduction.

## 2. Combining changes without adding their times

For an arbitrary term C(x,y), with any number of occurrences of either variable, suppose X →* X′ and Y →* Y′. Then

    t(C(X,Y),v) ≤ max { t(C(X′,Y),v), t(C(X,Y′),v) }.                    (3)

The reverse inequality holds by the parallel diamond. Advancing the first argument alone and advancing the second alone cannot both strictly improve the time. For example, with C(x,y) a Church pair and a test only on its first component, advancing y alone gives no improvement even if advancing x saves a round.

Here is a proof of (3). A complete development P° contracts all redexes present in P in one parallel round, inside first. In particular it does not contract a new redex at the root of a former nonredex application. If P ⇒ Q is any parallel step, Q ⇒ P° by induction using simultaneous substitution. A view in p+1 rounds at P is therefore attainable within p rounds at P°.

Consider two parallel steps P ⇒ Q and P ⇒ R selecting disjoint sets of redex **addresses** in P. A selected redex on one side may contain a different one selected on the other. Write Fork(P,Q,R) for the [inductive relation](../formal/FrontierResearch/FastestPoint/Development.lean) with variable, binder and application rules and the option to contract the root on either side alone. If Q and R display v immediately, P displays it. Indeed, at a root contracted on one side the other side still has a redex and could display only a hole. Otherwise recurse through the displayed nodes.

The crucial lemma is [preservation](../formal/FrontierResearch/FastestPoint/Disjoint.lean) of Fork under simultaneous complete development of P,Q,R. We give the substitution details because developing after inserting an argument may contract extra redexes.

Let g,a,b be substitutions on the free variables of P and let c,d be further substitutions for a,b respectively. For each such variable x assume

    Fork(g x, ((a x)°)[c], ((b x)°)[d]).

At most one of a x and b x is allowed to have a binder at the root. If either does, g x also must. Induct on the original Fork to prove

    Fork(P°[g], (Q[a])°[c], (R[b])°[d]).

* Use the hypothesis for a variable. Lift all five substitutions under a binder. Renaming commutes with complete development.
* At a nonredex application at most one substituted target operator is a binder. For an operator variable this is the hypothesis. For an application it would require selection of the operator's own root on that side. If either is a binder, the source operator after complete development and g is also a binder. This follows by the step from the parallel target to the complete development, considering a target variable separately. Use the two induction hypotheses, selecting that outer root on the indicated side if needed.
* At a redex (λx.M)N retained on both sides combine the two hypotheses by substitution of the argument Fork into the body Fork. When only the first side contracts, write N₁,N₂ for the two partial developments of N. Extend g at x by N°[g], a by N₁[a] and b by a fresh variable w. Extend d at w by (N₂[b])°[d]. The new variable condition is exactly the argument induction hypothesis and the binder observation above. The body induction now does the substitution **before** complete development on the first side and **afterwards** on the second. Interchanging the sides handles the other choice.

Identity substitutions prove the lemma. Induction on p now gives the p-round assertion for a Fork by the complete development observation and the immediate-view case. Apply it backwards to each cell of the grid of the two reductions in (3). Every cell has disjoint selections because the actions are inside the two respective fillings. Variable repetitions merely copy a selection in disjoint places. See [Grid.grid](../formal/FrontierResearch/FastestPoint/Grid.lean).

## 3. Changing representatives in an image

Suppose C(Fᵏ Ω,Fᵏ Ω) shows v eventually, where Ω = (λx.x x)(λx.x x). Let X,X′,Y,Y′ belong to im Fᵏ modulo β. Then the maxima on the two diagonals agree.

    max { t(C(X,Y),v),  t(C(X′,Y′),v) }
      = max { t(C(X′,Y),v), t(C(X,Y′),v) }.                            (4)

The times refer to the given syntax. Mere β-conversion would allow additive errors. To avoid this, first consider one slot of a context D with D(Fᵏ Ω) showing v eventually. Suppose D(X′) shows v within p rounds. Then there is **some reduct X₀ of X** with D(X₀) showing v within p rounds.

Indeed write X′ = Fᵏ W′ and X = Fᵏ W modulo β. Join X′ and Fᵏ W′ at J. Advancing X′ to J is free for an upper bound. Project the reduction Fᵏ W′ →* J to a reduction Fᵏ z →* L with z fresh, matching J outside z-headed spines. This is the mask of [C004](../formal/FrontierResearch/BohmView.lean#L112). D(L) shows v eventually, by lifting the inert Ω calculation to Fᵏ z and using confluence. The [rigidity argument](visible-recursion.md#5-recovering-exact-times-at-a-finite-depth) now transfers the p-round budget from D(J) to D(L) with z still free. Instantiate z by W and join L[W/z] to X to get X₀. There is no new application redex for D. See [Prepare.free](../formal/FrontierResearch/FastestPoint/Prepare.lean).

The two-slot Ω hypothesis lifts with both variables free and therefore also holds with either filling replaced by any member of im Fᵏ. Apply the preceding argument to the two opposite corners on the right of (4). This supplies independent reductions of X and Y. Use (3) at their common original corner. Exchange the corners to get all four inequalities. This proves [Rectangle.diagonal](../formal/FrontierResearch/FastestPoint/Rectangle.lean).

Without the Ω hypothesis (4) fails already for k = 0. Take C(x,y) = x (y I Ω) (y Ω I), with both x,y varying over the two Church booleans. Equal inputs give I, opposite inputs give Ω. A binder view has finite time on one diagonal and infinite time on the other.

## 4. Applying the rectangle

Use an [A106 anchor](visible-recursion.md#2-a-collision-with-a-controlled-finite-approximation) S at slope h ≥ 1. This means S is fixed, it satisfies (2) at h, and for every sufficiently large n there is a context M with

    M(x,S) = Fⁿ x = M(S,x)       for all closed x.

C012 gives the context at any probe collision and [Generation.approximate](../formal/FrontierResearch/VisibleRecursion/Generation.lean) gives (2) for that probe with h = 1. Choose one n and M. Given Z in D₂ take X in D₁ with Fⁿ X = Z. The two values M(X,S),M(S,X) equal Z. Take H,v with t(H Z,v) = p finite. The two fixed conversions bound both mixed times by p plus a constant.

Apply (4) to C(x,y) = H(M(x,y)), with both arguments ranging over X,S. They are in im Fᵏ for every k. For the Ω hypothesis use [Transfer.useSlow](../formal/FrontierResearch/VisibleRecursion/Transfer.lean). It needs only the bound (2) at S, the depth of X and the two mixed equalities to Z. It gives the view on H(M(Fᵏ Ω,Fᵏ Ω)) for sufficiently large k by [A106 §4](visible-recursion.md#4-moving-the-estimate-to-an-arbitrary-point). There is no requirement that k be fixed across the tests.

The time on H(M(S,S)) is therefore bounded by p plus the same constant. The fixed conversion M(S,S) = S completes (1) with X there replaced by S and Y by Z. Since any repetition gives such an S, the conclusions about finite lists follow.

Finally, in the finite case there is an anchor at every h ≥ 1 by the [pair construction](visible-recursion.md#3-doubling-the-number-of-rounds-per-iteration). Transfer to this anchor by (1) and add the constant for (2) there. This proves [Speed.timed](../formal/FrontierResearch/FastestPoint/Speed.lean) for every Z in D₂. In particular any single fast fixed point obtained above satisfies (2) at every slope, even though the intermediate anchors may vary.

## 5. Ratio one with unbounded differences

Here is an ordinary proof separating the two time tests on proposed answers. Use the [C007 generator](../research/claims/C007.md) U. Write B and N for literal constructors, using fresh names. The counters are finite Scott numerals.

    Z = λz s.z           N(a) = λz s.s a           B(t) = λs.s t
    C₀ = λa u d.B(d d Z u (N(a)))
    C₁ = λn a u d.d d (N(a)) u n
    D = λd a u p.p C₀ C₁ a u d
    Tⱼ(u) = D D Z u (Nʲ(Z))

    P = T₀(U)            Q = T₁(U)
    X = ⟨P,Q⟩            Y = ⟨Q,P⟩

The pairs are Church pairs. To count the time from Tⱼ(u) to the next B, allow a varying accumulator a in place of the first Z after D D. It starts at zero. Four contractions supply D's arguments and two inspect the last counter. A successor selects C₁ on its predecessor, with four more contractions transferring one successor to the accumulator and restarting. Zero selects C₀ with three more contractions, exposing B around a restart with accumulator Z and last counter one larger than the old accumulator. The payload u is never used as an operator. In all waiting states there is just one redex outside the payload, the next spine contraction. In particular d still heads the recursive call under the last pending binder. The whole state is an application with a binder at the head of its spine.

Consequently Tⱼ(u) = B(Tⱼ₊₁(u)). For n nested B layers ending in a hole the minimum time is exactly

    tⱼ(n) = ∑ (10(j+i)+9) over 0 ≤ i < n = 5n(n−1)+(10j+9)n.

This remains true for arbitrary closed u. Independent payload reductions have no effect on the calculation. The two projections therefore give opposite time advantages of 10n up to fixed additive constants. This proves X ≠ Y and the failure of (1) in both directions.

**All observers.** Suppose H X shows any finite v within p parallel rounds. Take p complete developments, which suffice by §2. Mark the initial P,Q states separately. All surviving copies of a given coordinate progress synchronously. A step outside a waiting state may duplicate or erase it, including on a round when a B is exposed. It cannot contract across that state as operator. On exposure treat B as exterior syntax and retain a mark on the new state.

Replay on H Y. For source P and replacement Q take ten extra rounds inside the replacement marks just before each source exposure. These still leave the last step for the exposure round. For source Q and replacement P let those replacements idle in the first ten source rounds per layer. They idle also during the extra rounds for the other coordinate. Otherwise replay all exterior choices and advance the marks by one step per source round. This matches every exposure, and the same visible constructors suffice because no waiting state admits an immediate non-hole view. The budget on H Y is at most

    p + 10 max { n | 5n²+4n ≤ p } ≤ p + √(20p).

Interchange X,Y for the reverse bound. Thus the ratio conclusion of [A106](visible-recursion.md) holds even with varying observers and views. Its relative time test alone misses the failure of the additive test. Also, every varying tuple observer on these two inputs passes the generation and nonrecurrence tests of C008. Indeed any computation losing all marks would replay to the same literal endpoint on all tuples. A surviving mark retains a reduct of U. Advance every payload beyond the size of a proposed recurrent representative before joining, as in [A106 §7](visible-recursion.md#7-what-the-example-tests).

**Scope of this control.** In fact a separate syntactic argument proves infinity here. More generally, suppose one H gives T₀(u) and T₁(w) on two points of D₂. If probes i,j collided, use the same two-slot expression M and sufficiently deep X₀,Y₀ in D₁ mapping by Fⁿ to the two points. Then

    H(M(X₀,Sⱼ)) = T₀(u),       H(M(Sᵢ,Y₀)) = T₁(w).

On the first path mark the designated recursive seed of Sⱼ. Join to the indicated target and complete any pending layer on the target side to get Bᵐ(Tₘ(u′)). All surviving marked seeds lie in u′. Indeed each is a redex V V with a normal three-binder half, whereas the sole non-payload redex is D D with four binders. The [finite replay](../formal/FrontierResearch/Tail.lean) can replace Sⱼ by a sufficiently high iterate on an arbitrary terminal term, changing only the payload in this endpoint. Choose a preimage at that depth of Y₀. Thus H(M(X₀,Y₀)) equals T₀ with some payload. The other path using Sᵢ and a deep preimage of X₀ makes it equal to T₁ with another payload. The formula for tⱼ and the constant conversion bound forbid this. This argument applies to the first projection of X,Y. It does not require a general implication from additive differences to infinitely many solutions.

## 6. What remains

Can a finite fixed set include a point that fails (1) against the fast one? Equation (4) bounds the time at M(S,S) using M(X,S) and M(S,X). For the opposite direction it also involves M(X,X), which need not be X up to β. Neither argument gives a cutoff in (2) independent of p. Terms with indistinguishable observation times can still be inequivalent. [Q001](../research/questions/Q001.md) remains open.
