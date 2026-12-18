# How long can a display follow the repeated choices?

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7825982265) · [First bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7826577947) · [Checks](../reviews/meeting-prefix.md)

This is a variant of the conditional count in [Nested cuts §6](nested-cuts.md#6-an-operator-with-a-conditional-count). A **finite** negative certificate with parameter m ≥ 2 implies the following strict bound.

> Start at its old operand U. Follow any display through d choices to literal P and continue by the canonical openings of P. If the first j choices agree with the repeated choices specified by the comparison, then
>
>     (m−1) j < m d.                                                    (1)

In particular d > 0 and for m = 2 a split occurs before 2d matching choices. This works even if **P =β S**. The previous argument using agreement all the way through a pending self-application required separation, or a separate price estimate ensuring agreement. The change here is a normal tag in the field, provided by the recursive call's right half. We can read it one field past the last shared wrapper. The inequality is relative to d. It allows both d and j to be arbitrarily large.

These are ordinary proofs in pure β. The operator below has at most two closed fixed classes, including all nonnormal terms. Its exact count and [TLCA 25](../research/problem.md) remain **open**.

## 1. A tag with a known origin

Use the single list and effective padded controller of [Nested cuts §§1,5](nested-cuts.md#1-the-list-and-the-new-terminal). Write application to the left. At free p,q set

    t₀ = λh.h I                             s(t) = λh.t h I
    G(t) = q p q a t                        H(t,x,v) = p p q a t (a x) v
    Bₑ[x] = λa.a e (H(t₀,x,G(t₀)))
    f = λp q a t w v.p p q a t (a V(t)) ((p p q a (s(t)) w (G(s(t)))) v)
    g = λp q a t.H(s(t),U₀(t),G(s(t))) G(t).

Here V and U₀ are front and back raw prints. Use I = λu.u, J = λu v.u v, K₁ = λu v.u and C = λu v w.u w (v w). Take

    D = λr q.q J I I I (q J C K₁ I r (r r q)).

Install p=f and q=g. Write B = B_D, F = λx.B[x], S = A A I with A = λl v.B[l l v]. Let Q be the normal four-operator Church tree of

    (C I I I (K₁ I I)) R

where R is the [forward SKI compilation](../formal/FrontierResearch/Generator.lean#L52) of **λe x.Bₑ[x]**. Put P = D D Q. Thus

    S →² B[S],                     P →* B[P].

The only redex of P is D D. Firing it puts D in the tag argument of the inner traversal and creates D D again under the waiting q. Supplying Q, the all-I traversal returns I, the second returns λe x.Bₑ[x]. Perform the latter decoding before applying it to D and the recursive P. The free e is used exactly once in the result. In particular the exposed tag binder is from the **operand** D, and so are both halves of the pending call. This prescribed opening extends full development. Iterating it, with the usual exterior waves, overtakes every finite reduction from P.

For precision the prints have form B¹⁰[M(t) I] at free p,q, M(t) = t I T p q t. Normal T on each side gives M(t) →* λi.Ŷ at the corresponding numeral, with Y = Bᴺ[x] and every application in Ŷ guarded by i. Use N ≥ address + 10. The back always uses x = S. The front uses a certified closed fixed input, default S. Use the finite replay in §2 for certification. The [installation](nested-cuts.md#5-a-computable-test-for-the-threshold) is unchanged. In particular D is closed normal and independent of the installed program. All uses of B in the normal generators are at free p,q. The schedule may read its own installed syntax by program recursion, checking finite traces only. No run of the schedule is needed to write the syntax from its index.

Every raw print in this schedule gives B¹⁰[Y] by reduction, so represents its fixed input. The [opposite expansions](delayed-register.md#1-no-extra-stage-argument) at the same address give B[V(t)] =β B[U₀(t)]. The added head and D are identical on both sides and the slots and expansions inside H are unchanged. Thus every printed input equals S. This argument requires only the positive fixedness proofs.

A finished field has the outer binder and head with literal D and a finished list as in [Nested cuts §1](nested-cuts.md#1-the-list-and-the-new-terminal). An old wrapper a x travels whole and once in each further completed expansion. All additional slots come by reduction from raw prints. A **display** of depth d follows a choice of wrapper at each of d nested finished fields and ends at literal P. At d = 0 it is just a reduction to P. Keep local names free when working at a payload. A spelling of a closed fixed input has a field reduct and every payload in any finished field is again such a spelling, by joining the literal field on that input and preserving old wrappers. This includes spellings with free names when the conversion holds openly.

**Root test.** On this promise reachability of literal P is decidable. Use the [two-operand stops and finite weak head tests](nested-cuts.md#2-the-root-test) on the three normal targets D,D,Q. The change merits a check. A successful stop gives a reduction. A permanently unfinished test without a finite discrepancy would give disjoint holes lacking weak head forms under their local names. Substitution cannot unblock such a head computation. The first traversal still demands every subtree of Q and all its leaf kinds. The second prefix still demands the supplied J,C,K₁,I before decoding the field. A loss there or on the intervening spine prevents the binder. The additional argument r must give the literal normal D at the rigid tag, since the term admits a finished field reduct and tags must join. A hole in this argument or a hole in the supplied D cannot do this. Here the bare r is a variable occurrence, so damage there either blocks the surrounding computation or passes a whole missing term as the tag. The old recursive argument must again be a spelling. Over four calls all nodes of r r q in the two original halves are demanded as in the cited test. This excludes every unfinished case. Finite mismatch traces suffice for negative certificates.

The [normalization allowance of three](nested-cuts.md#3-the-terminal-in-a-normalization) still applies. Mark the whole D D. The new r in tag position makes no new marked self-application. Blocking the two recursive occurrences of r has exactly the same effect on the sequence of operator roots. In the proof by open replacement, replacing a generation by z gives the same B layers now with tag D and old terminal z Q. A blocked traversal elsewhere does not interfere with that argument after the boxes are erased. The early cuts also admit just the additional rigid head and normal tag in their exterior pieces.

## 2. Finite data and repeated choices

Require paths

    a : x →* E[U] ←* B[x],                  b : x →* U,                  (2)

where x is closed, E is finished and b is the restriction on the old x in the right arm. Thus U is closed and the other slots come from raw prints. Supply also the fixedness proof. Such data exist for every fixed x. In the following constructions the letter a for a path is separate from the field name.

Use the [labelled routes](key-feedback.md#4-routes-under-a-directed-bound) on this list. Give common initial nonnegative integer weights. A contraction adds the application and binder weights plus one to the result root and the replaced variable weight to each substituted root. Finite routes agree if their chosen wrappers coincide at a common labelled completion. The facts used here are labelled confluence, independence of the completion, invariance under resetting weights at the source, and bijective transport along a **specified** reduction. They follow as in items 1–3 there. At a common endpoint the individual head of each old wrapper projects to a unique earlier path by [noncrossing](gate-intervals.md#1-noncrossing-without-a-normal-form), and the old head has only one later copy. This is all that is needed of the field in those proofs. Our extra rigid head and tag do not supply or discard any wrapper. A route of infinite length is a compatible family of finite routes.

At x define α by transporting along a, choosing the indicated U, and continuing there with ρ, the transport of α along b. This defines all finite truncations inductively. In particular it does not assert that two paths to U induce the same transport. The canonical route at P keeps the old slot at each prescribed opening. Continue every display by that route.

Use the [repeated squares](stored-keys.md#2-the-same-child-at-each-comparison). Start with s₀ = U and t₀′ = id on U. Given tᵢ′ : U →* sᵢ, take a common labelled completion of a and b followed by tᵢ′. Finish the field on the E side retaining its indicated slot. Write

    pᵢ : sᵢ →* Eᵢ[sᵢ₊₁],                 tᵢ₊₁′ : U →* sᵢ₊₁

for the path out of sᵢ and the restriction of the other path to that very U. The transport of ρ along tᵢ′ takes the indicated wrapper and continues with the transport along tᵢ₊₁′. This holds by the square itself, regardless of any equalities between payloads.

Fix an integer m ≥ 2. Supply p₀ through pₘ₋₁ nested at those slots, as a path from U. Starting afresh on U with distinct preorder numbers, use the [ordered history rules](splitting-heads.md#getting-an-old-operand-edge). At a contraction with application word a₀ and binder word b₀ prefix a₀ R[b₀] to the result and v A[b₀] to a copy inserted at a variable with word v. Count every number and every bracket with its enclosed contents recursively. Let K ≥ 1 bound all contracted binder word sizes on this finite path. Write r(V) for the maximum number of right application edges on a syntax path in V. Compute

    M = max { r(V) | U →≤2K V }                                          (3)

by bounded individual β reduction, including U. One may use any larger finite M. This bound may be very large.

Require squares through enough pᵢ for the following walk. At y₀ = U start with u₀ = id. Given uᵢ : yᵢ →* sᵢ, require a negative root test at yᵢ. At i < M factor uᵢ followed by pᵢ to the [early cuts](nested-cuts.md#4-all-earlier-operands-at-once) and follow the indicated slot. Use its early payload yᵢ₊₁ and the actual remaining reduction uᵢ₊₁ : yᵢ₊₁ →* sᵢ₊₁. Stop after the negative result at index M. Supply the traces, including the labelled factorizations, for replay. All checks concern finite syntax. The repeated route determines which choices to use without reference to another display.

An early descent preserves the remaining length of a competing positive display that agrees at the chosen slot. It also preserves the residual agreement of the routes. Here we use the [forward cut proof](labelled-cut.md#2-direction-of-the-cut-comparison) with agreement given directly. Factor first the prescribed head steps up to the common stops. An old selected wrapper marked there travels whole. In a labelled completion its mark on that wrapper must have come from the same copy in the competing field. A fresh print or a copy inside a payload cannot put the mark on that old exterior head. For a tail stop use the enclosing whole tail, then restrict to the indicated child. Thus the competing first payload is reached from the early input itself, with no need to advance the terminal. Use the same steps in the factoring of the supplied path. Weak head exchanges and the common completion retain the additive endpoints. The two remaining routes are therefore compared with the route pulled back along the actual uᵢ₊₁. This argument uses the single selected occurrence. It does not infer that every possible early choice avoids P.

In particular a display from U of depth d ≤ M cannot agree with ρ for d choices. After those d descents one would have y_d →* P. This includes d = 0.

**Coverage.** Any closed fixed x outside P gives such a certificate. All the sᵢ are reducts of U, and the yᵢ reduce to them. All these inputs are equal to x with enclosing names free. All the root tests terminate and any hit would give x =β P. Thus use, for example, m = 2 throughout, enumerate every finite certificate at some address and take N = address + 10 + M for approvals. The argument of §1 forces each approved x to equal S. The unrestricted count is two if P and S differ and one if they coincide. No assumption about termination of the fixed inputs enters this argument.

## 3. Proof of the prefix bound

In fact we show

    j ≥ d   implies   (m−1)(j−d) < d−M.                                  (4)

Use ordinary integer differences. The case j < d already satisfies (1). At m = 2 this gives j < d + max(0,d−M). In general choose a counterexample to (4) with d least. Then d > M by §2, so j ≥ d+1.

### Forcing two openings

Project the prescribed m nested splits across the counterexample by residual squares. Use the ordered histories and, separately, additive weights. On the display side the steps in the terminal all start with the redex D D. Mark it and, each time it fires, its successor under the waiting binder. Track all copies.

Suppose no successor ever fires in this projection. Complete to a display, retaining the old route, of depth e ≤ d+1. Here is why this is possible.

* With no first opening the terminal is unchanged. The exterior work moves old wrappers whole.
* With one opening replace the next marked D D by a fresh variable z as soon as it is formed. Leave any other unmarked subterms alone. Replay the projection after the first opening with that replacement, including copies and erasures. From the same term just after the opening the prescribed traversal gives B[z Q]. Join **with additive weights** and finish the exterior from this last presentation, which retains the old z Q unchanged apart from root weights. Restore D D for z. The resulting choice is the transported canonical one. Indeed one can give z the weight at the replaced root, keep the interior of D D in reserve, and put it back with the resulting root weights on all surviving copies. Contractions outside those copies do not inspect the interior. This also covers reduction under the waiting binder before Q is supplied.

On the supplied side the first m fields on ρ have already been exposed and their old wrappers survive. Thus e < m is impossible. In that case e ≤ d+1 ≤ j and a literal P would have to occur at an already exposed binder, including at the root for e = 0. Hence j ≥ m. Restrict at the m prescribed choices and prepend tₘ′. This gives a display back at U with depth d′ = e−m and agreement at least j−m. But

    d′ ≤ d−(m−1) < d,        j−m ≥ d′,
    (m−1)((j−m)−d′) ≥ (m−1)(j−d)−(m−1) ≥ d−M−(m−1) ≥ d′−M.

This contradicts minimality. Thus two successive marked contractions occur.

### An old edge and a common tag

The first contracted binder has the displayed left D history. The next contains the displayed right D history from the operator r of r r q, even when formed before q is supplied. Residuals of a contraction retain the contracted binder word, so both sizes are at most K by the ordered squares. Use the [old operand argument](splitting-heads.md#getting-an-old-operand-edge) to reach a V of (3) still giving this display at depth d, with the final operand edge of D D traced intact to V. Its descent uses only the two binder histories. The selected redex alone can start work in the terminal. Each preparatory contraction has binder word different from its left binder word, so the residual projection does not open it. Completing the exterior preserves the d selected wrappers and their canonical continuation. Thus the new path through V retains the same route, which is what is needed here in place of minimum depth among all displays.

Compare two paths from x. Take b and this repaired display through V, or take a and put the **same** repaired display in the indicated U. The short route agrees with α for at least j choices and the long one for at least j+1. In particular they agree through d+1. On the short arm open P canonically **twice** and on the long arm **once**. Now take an additively labelled common completion, finishing the exterior as needed. In the selected payload after d+1 choices both arms already had a field with a rigid head and a normal tag D. These are at the same position since the d+1 wrappers agree. The tag persists even when the subsequent choices differ. We have made no identification of terminal self-applications at the join.

Project the path to the **outermost binder of this tag** back on each arm. Give width one to each of the d+1 right edges of the selected wrappers leading to their payloads. Give all other right edges width zero. In a reverse contraction into a substituted occurrence collect the widths through the body down to that occurrence on the old operand edge, keeping the suffix in the operand. These are exactly the [interval rules](gate-intervals.md#1-noncrossing-without-a-normal-form).

* At the two pre-opened presentations the old edges retain their units and the tag lies in the same rigid position. At one prescribed opening the tag projects through the argument e of the decoded operator to the **bare** r supplied by the old right D. None of the widths lies inside this opening.
* On the short arm go back one more opening. Its recursive right D comes from the **second** r of r r q. The path passes through the payload edge of the new old wrapper. That unit first returns to the argument supplying the recursive call to the decoded operator. Supplying q does not turn the selected half into a copy of Q. Undoing D D collects the unit on its right edge. One can use the order of §1 throughout, with no work in either half or inside the recursive call before it is needed.

Thus at the two depth-d displays inside U the projected path goes to the same right D binder. Its immediate operand edge carries one on the short arm and zero on the long. The d old units above it are identical, with one extra **outside** the display on the long arm. Back to V this last internal edge is intact. Hence the intervals on the common path above it in V are identical with a shift by one. A width greater than one would cross its translate. Noncrossing gives d ≤ r(V) ≤ M, the final contradiction.

This argument only requires the displayed path through V to be the same on the two arms. It would not suffice to know that both reach some call P by taking unrelated paths from U.

## 4. The first exit of an approved input

Let δ be the least display depth and h the minimum δ on raw prints. Write L for the minimum of N+δ(x) over instructions, including defaults. Use infinity for an empty minimum. The [threshold calculation](nested-cuts.md#5-a-computable-test-for-the-threshold) applies with §1. In particular

    L+5 ≤ h ≤ L+10,                  δ(S) = 1+h.

For the latter, the last argument I in S cannot give the normal Q. Every raw choice can be reached in one field and the old choice gives S again. A merger is equivalent to finite L, since all slots in every display from S represent S and P has cofinal canonical openings.

Use a certificate (2) with a taking at most A ≥ 1 and b taking at most B₀ parallel rounds. Consider any depth-d display at x. If it agrees k choices with α then

    (m−1)k < m(d+B₀).                                                   (5)

Indeed project across b. Each parallel round adds at most one opening in the terminal, since its sole redex can be contracted at most once and the next marked redex is new. Complete that opening canonically and retain old choices, transporting the route. Apply (1) at U. Therefore a first disagreement after a finite k exists.

Now take k maximal. Project over a instead. If the choice is the indicated one, the remaining display at U has depth at most d+A−1. Prepend b to obtain a display at x, losing exactly one shared choice with α. For precision, if a depth zero display remains unchanged in the projection it cannot be at an exposed field binder. All positive projected displays can be completed outside the terminal without affecting its depth. Each projection uses the additive squares so restriction at the designated wrapper gives the transported tail. Repeat k times. At the next step the choice differs. A fresh selection is a reduct of a raw print. An old selection other than U also comes by reduction from a raw print, by the **right arm** of (2). There is no auxiliary conversion charge here. Prepend the path from that print. Hence

    h ≤ d + (k+1)(A−1).                                                 (6)

In particular, if L is finite and N+d=L at a minimizing approval,

    N+5 ≤ (k+1)(A−1),             (m−1)k < m(d+B₀).                       (7)

This also rules out A = 1 at that minimum. The bounds refer to the same display and the same first disagreement. The upper bound on k in (5) depends on d and so supplies no computable bound on L. The following control tests that limitation.

## 5. A late split with just one unfiltered seed

Allow one unfiltered front instruction, leaving the negative rule in force for the only other nondefault input. Even for arbitrarily prescribed m, the ratio k/d at the minimizing negative input can approach one. For each proposed total computable bound on the local certificate there is a control with a later split. This is a control on the local argument, **not** an instance of the proposed full schedule.

Use the two-entry stream of [First split §§1–2](first-split.md#1-a-shift-of-two-stream-cells) with the new field and terminal throughout. Use n for its deferred parameter and write C₀(u,v) for the one-front expansion with root payload u and old payload v, including the tag. Write ⟨u,v⟩ = λc.c u v, E₂ for second projection, and

    A₀ = λb y.⟨y,⟨B[y],b b (B²[y])⟩⟩
    Z(y) = (λw.⟨w,⟨B[w],A₀ A₀ (B²[w])⟩⟩) y
    z = Z(P)                       J₀(y) = ⟨P,y⟩
    w = ⟨P,⟨B[P],Z(B²[P])⟩⟩.

Both z and J₀²(z) reduce to w. Write read(y) for the deferred program applying y to 2n copies of E₂ then first projection, in the head order there. Set

    Y(y) = B²⁰[read(y)]
    T(y) = R₀ R₀ y                 R₀ = λr y.C₀(Y(y),r r (J₀²(y))).

At 0 the unfiltered input is B²ⁿ[P] with N = 10. As there, use the intermediate guarded stream expression under the decoder. Before executing read one can reduce the raw print to Y(z). In the other order one gets the correct normal code for the instruction when n is computed. The tag is guarded like every other piece of B. At 1 take x = T(z), U = T(w). We have

    T(z) →* C₀(Y(z),T(w)) ←* B[T(z]],               T(z) →* T(w).

On the left use the two T head steps then J₀²(z) →* w. On the right use one front, the raw reduction and z →* w in the old input. This is (2). Since we require an actual right arm, there is no need for the second unfiltered seed used for the earlier auxiliary conversions.

Here the repeated squares themselves can be supplied **before** computing n. Inductively sᵢ = T(vᵢ) with vᵢ a reduct of w, v₀ = w, and tᵢ′ works only in that stream. Reorder preliminary stream work past the two head steps of T(z), retaining labels. On the front Y(z) take the corresponding reduction to Y(vᵢ). Inside the continuation join the two paths

    J₀²(z) →* w,                    J₀²(z) →* J₀²(vᵢ)

by labelled confluence to get vᵢ₊₁. There is an explicit choice avoiding any printer work. Let W₂ₗ consist of 2l entries P,B[P],…,B²ˡ⁻¹[P] followed by Z(B²ˡ[P]). Take vᵢ = W₂ᵢ₊₂, reached from w by i unrollings at the tail. From w unroll i+1 times. From J₀²(vᵢ) open the second added P once and the original P in each stream entry and final Z argument twice. Both give W₂ᵢ₊₄. The latter openings are exactly the residual copies of opening P twice in the Z argument before the unrollings. Substitution exchanges therefore give equal additive weights. This uses no step of read. Now pᵢ exposes C₀(Y(vᵢ),T(vᵢ₊₁)). The early inputs are T(J₀²ⁱ(w)), by moving the two head steps first and retaining the literal continuation in its wrapper. Each has a negative root test. The only two-operand stop has final argument a pair, whose rigid head after one binder cannot become Q. Thus every finite walk, including the one for (3), is available.

Use [the index order there](first-split.md#4-the-entire-local-certificate-before-the-depth-is-chosen) to compute n last. For the proposed bound g choose n > max(g,M,N₁+12). This calculation is made by the program read consults, from its own index. Syntax installation, the finite comparisons and the padding N₁ precede the choice. As in the original control, take g total on finite data without requiring a prior proof of totality of the whole printer. The remaining fronts and all backs use S.

At either T(z) or T(w), choosing i continuations then the front, with no fresh departure, has minimum cost

    i+21+max(2n−2i,0).

Indeed read exposes that stream entry. Its earlier stops have final operand first projection or a term with a pair reduct, neither giving Q. A departure to a fresh raw costs at least 1+h, including inside a literal field. This is the [same head calculation](first-split.md#5-depths-and-the-actual-first-split). The minimum without a departure is n+21 at i=n. The seed makes L finite. All contributions using 1+h or δ(S) exceed L. Hence

    L = min(10+2n, N₁+n+21) = N₁+n+21.

Both x and U have minimum depth n+21. The exhibited display follows n repeated choices then the front, since the squares retain the continuation at every step. Thus k = n on this display. This rules out replacing (5) by any such local bound, and even a uniform upper slope strictly below one with a computable additive constant. For the latter choose n sufficiently large for the proposed rational slope and constant. The control is silent about authorization of the seed itself.

## 6. Remaining problem

The shared-prefix implication works without assuming that only one wrapper has the class of P. The unfiltered example rules out using it to bound the first exit solely from the negative trial. It also shows why the total cost in (6) cannot simply be replaced by one preparation cost. The estimates do not give a merger when the seed must itself pass the rule.

The next test is whether a sufficiently late authorized program can be kept intact **on every repetition** of an earlier comparison. A reason based solely on the programs actually run by the first comparison fails in [Earlier releases](earlier-releases.md). The new question concerns the residuals of the comparison meeting a protected program with no independently reducible stream. In particular changing the syntax of a program that has not been run is not justified by the prefix argument.
