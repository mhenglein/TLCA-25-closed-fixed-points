# Choosing fixed classes by the number of cells in a recursive call

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7772776622) · [Failure of splitting](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7772845060) · [One cell](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7773040445) · [Arbitrary blocks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7773154021) · [Checks](../reviews/splitting-heads.md)

Write Cₐ x = ⟨a,x⟩ = λs.s a x, using a fresh s. Use pure β throughout. A word w acts by prefixing its letters as Church pairs, first letter outermost. Allow arbitrary closed letters, even divergent ones.

**Result.** On a proof X = w X with a nonempty word, one can decide whether X has a presentation ending in self-application as defined below. The test recovers the length of the repeating block in the syntax, even if all the letters are identical. For each L ≥ 2 a single closed operator can keep **any computably enumerable selection** of fixed classes presented by blocks of length properly dividing L, simultaneously across all these lengths. One may keep exactly two there, and prescribe which two. We give its full periodic action.

**Obstruction.** Every operator adding L cells in front of its argument, even with arbitrary programs for the letters, has infinitely many disjoint cycles of every period m with block length mL. The same is true without any such presentation. Two test inputs suffice for the obstruction. Thus the prescription leaves the total count infinite. [TLCA 25](../research/problem.md) is open. These are ordinary proofs.

## 1. Where splitting fails

For M(a,b,T) = ⟨a,⟨b,T⟩⟩ consider the equation

    X(z) = M(z c,z K,X(z))

with z free, c and K closed. An approach to the [exceptional parameter](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e409cc5a6861d102b3833dd1ca0cbbb24dc1e8ab/notes/exceptional-row.md) was to recognize off-key solutions by exhibiting an open Y = M(a,b,Y), allowing z as an extra parameter, with Y[z c/a,z K/b] = X(z). This would be searchable. Indeed some solutions at coincidence admit no such proof. Take P(u) = λd.⟨u,d d⟩ and X(z) = P(z K) P(z K). It unfolds by one cell at a time.

In a join with X(z) mark the two substituted arguments on the Y arm. Their rigid heads cannot supply binders. The path replays with surviving marks restored to a and b. Every reduct on the other arm has a finite prefix of cells followed by P(u) P(v) with u,v reducts of z K. Each mark lies at a whole letter since these are the only free z positions. Thus even after restoration the tail repeats a single letter after one further step. Projecting far enough in Y gives a = b, impossible.

But even for **different normal** c,K put

    R = λr h.M(h c,h K,r r h),               X(z) = R R z.

Each reduct has a finite prefix followed by Z z with Z closed. Before the argument z is supplied the operator stays closed, and once supplied we have two cells with a reduct of the same original tail, by exact weak head factorization. Induct down the strictly smaller tail. No mark can cover the bare operand z or occur inside Z. Restoring a,b in a join therefore gives a tail omitting both letters. Its very next projection contradicts the open alternating law. The tests below instead detect a property of the recursive call that forces coincidence.

## 2. Displays

Allow an open **cell** λs.s D T with arbitrary D and T, including dependence on s. Descend into its last operand T with s still free. A **half of width k** has the form

    λr.(k cells ending in r r),                   k ≥ 1.

The last expression is literal. A display of width k at depth d is a reduction to d cells ending in A B for two halves of width k. The halves may differ. They and the letters may depend on outer binders.

Every further reduction keeps the width and changes depth by a multiple of k. Work apart from the terminal application reduces letters only. Firing that application exposes k more cells ending in B B. The copy of B is inserted capture-free. This proves by confluence that existence, width and phase d modulo k are properties of the β-class. In a common reduct, the first application instead of a cell determines the depth and its operator determines the width. Prefixing m pairs preserves existence in both directions and adds m to the phase. Hence on the promise

    X = w X,                    |w| = m > 0,                              (1)

every width divides m. Moreover the infinite sequence of projected letters repeats with period k. After d+k projections to the second field we have identical halves applied to each other, with the old outer binders already instantiated. Each further k projections returns there. Since the sequence also repeats from the start with period m, the k-periodicity holds from the start. The same argument works for the sequence of tails.

We prove the following **decision rule**. Given (1), compute whether there is a display and, if so, its width and phase. No normalization tests of the letters are needed.

## 3. A finite depth test

Consider any W convertible to a word prefix with arbitrarily many cells, including any open tail reached by descending from (1). More precisely, for each n it is convertible to n nested Church pairs with some final argument. Weak head evaluation exposes an abstraction, and its open body reaches the bound variable with exactly two operands. The last operand again has the promise by confluence. We use [exact weak head factorization](../research/claims/C019.md), including under a binder after opening it.

To decide whether W reduces at its root to an application of halves of specified width k, take every naked redex (λr.C) B encountered on the head walk to the first abstraction, with no further operands. Check as follows, rejecting only this stop on a shape mismatch.

1. With r fresh walk C through k cells by the preceding procedure. At the end require weak head r N with exactly one operand. This is a test of the open syntax. Each demanded head exists because after installing B the corresponding cells and the next tail exist. A divergent head computation would persist on substitution.
2. B must reach a binder since B (N[B/r]) supplies the next cell. Write the binder as λu.E. Inspect E similarly with u free through k cells, requiring final head u J with one operand. For this test u would be filled by N[B/r].
3. Test whether N reaches bare r. Its head exists since N[B/r] must now supply a binder, being the operator after those second k cells. If it reaches r, the second half was used at B itself up to β. Test whether J reaches bare u. Indeed B (J[B/u]) must produce more cells and, by the shape just found for B, its tail after k cells requires J[B/u] to supply a binder. Thus this last head also exists.

All local names in these tests are kept fresh. At each successful step the remaining tail is convertible to the promised stream tail after installation, including in the open binder context. This follows by comparing the two exposed cell heads, without choosing a value for s. The order in step 3 matters. A failure there ends the check of this redex.

Success yields the required reduction by working in the two parts separately. Conversely factor a path to an application of halves, stopping at that redex before it fires. It comes from a naked stop on the head walk followed by internal work. Factor also at each demanded open head. The tests there must succeed. On root failure, every display of positive depth factors through the first exposed cell, with its last operand reducing to the tail of the display. This decides the test through any given depth by recursion.

## 4. Computing the depth bound

From (1) find ordinary paths

    X →* U,                  X →* m cells ending in U.                    (2)

Join X to w X and use the literal tail on the word side. U again satisfies (1). Find a further comparison

    U →* Z ←* w(w U).                                                     (3)

Use two separate labellings, ordered histories for (3), then additive weights for (2). Only elementary residual facts from [§§92–93](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#92-one-history-for-all-later-choices-of-proof) and [noncrossing](gate-intervals.md#1-noncrossing-without-a-normal-form) are needed. No result about separation, costs or printers from the coupled construction is assumed.

### Getting an old operand edge

Number the nodes of U individually in preorder, operator before operand. In the ordered histories, at a step with application word a and binder word b prefix the result root with a R[b]. At each substituted occurrence with word v prefix the inserted copy by v A[b]. Here R and A make single bracket symbols enclosing their argument words. Do the substitution before prefixing the result. The size of a word counts numbers and all brackets, including their contents. Let h be at least one and at least the largest size of a **binder** word contracted on the U arm of (3).

Suppose U has a display of minimum depth d, ending in A B, using A,B now for the two halves. Project the U arm of (3) across this display by ordinary residual squares. Each of the first two openings of the displayed terminal is forced. In fact every display reached from Z has depth at least d+2m, since the first 2m cells of w(w U) persist. Each opening adds k ≤ m. At an opening the binder history equals that of a contracted binder on the given arm. Residuals of a redex preserve its binder word, since prefixes on the whole redex affect its application alone. A contraction copied in a square may act in several places, and an erased contraction need not act at all. The substitution and prefix laws give the same labelled endpoint on the two arms, as in (219) of the cited source. The second opening contracts a newly created redex. Its operator history contains the original B binder word, with the variable prefix and an argument bracket for the first binder. Thus both binder histories at the display have size at most h.

We spell out why at most 2h ordinary steps from U suffice to make the **right edge of this terminal application** an old edge. Give each current source fresh numbers. Maintain a display at the same minimum depth d. Consider just the two current binder histories.

* If an innermost bracket in either uses a singleton binder number different as a word from the first binder history, contract that original redex. A singleton at contraction retains its parent application and side from the numbered source, so this redex exists there. Project this step across the current display. It cannot open the terminal, since its binder word would have to agree. The depth stays d. After fresh numbering at the new source the total number of brackets on the two binders strictly falls. Indeed substituting old histories for new numbers recovers the histories after projection, unchanged on the two binders. The contracted number no longer occurs as a final node number but does occur in the two words taken together. It can enter the recovered words only through a substituted history containing a bracket.
* Otherwise the first binder has singleton history c. Every nonsingleton node history contains an innermost bracket, so this follows by applying the failed test to that binder itself. The terminal is a survivor of the original redex with binder c. Its right binder is clean in the sense of [§93, (224)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#93-a-literal-recursive-call-in-every-spelling-after-bounded-work), since no innermost bracket uses another binder. It connects directly to the application and therefore has singleton history too.

For clarity, the last use of (224) concerns just an immediate operand. Here is a short verification. Call a word dirty if it has an innermost bracket on a singleton different from c. Dirt persists at a tracked root on replacement or contraction there. Let g be the original application number. Throughout, nodes of origin at most g and operator children of applications of origin less than g have singleton or dirty histories. Origin means final number. For the first assertion a new prefix on a singleton comes from its earlier parent binder or from its earlier parent application with operator covered by the second assertion. For the second, a singleton operator there has origin at most g. Contracting at that child uses its own operator, covered by the second assertion, and replacing a variable uses its earlier binder, covered by the first. In each case a changed boundary gets dirt. This gives simultaneous induction.

Trace the old operand in the selected surviving copy. The root can first change by exterior substitution for an old variable, or contraction at the root. An exterior binder has earlier origin than g, so gives a dirty boundary. To cover contractions, colour the original operand blue and everything substituted from outside red, even copies of the same redex. Blue nodes have singleton or dirty histories, and every colour change has a dirty child. These properties are preserved because every blue binder in the operand differs in origin from c, so its contraction prefixes dirt. At a clean red binder the application must be red, and each blue body or argument root is already dirty. Insertions at red variables retain dirt on a colour change from either the occurrence or the inserted root. Capture avoidance keeps internal binding edges monochromatic. This proves the properties by induction and in particular gives a dirty prefix at any first root change. Thus the clean right binder has retained its original operand edge. This reasoning does not assume that the operand was a half in the source.

### Shifting the intervals

We now have U →* V in at most 2h steps and a display from V at depth d with the terminal operand edge traced back intact to V. Append these paths in both copies of U in (2). Join the resulting displays from X by the additive labelled diamond of the noncrossing lemma. Extend the common endpoint by further terminal openings until both old terminals have opened at least once.

Choose the path to the final **right binder** of the pending application. Give weight one in the interval calculation to the right edges into the tails of the first d+m cells. Give zero to all other edges. Project back along both paths. The right binder pulls back through each opening to the previous right binder via the right r insertion. All width in the k exposed cells, together with any width on the new terminal operand edge, collects on the old operand edge. Consequently at the two displays the old operand edges carry respectively m and zero. The paths to that edge otherwise have identical widths in the copies of the d-cell display, with m extra initial units on the longer arm.

The operand edge survives backwards to V, so these last m units on the short arm stay **on that edge**. Above it the same path in V has the same sequence of widths on both arms, summing to d. Their intervals are shifted by m. An interval of width greater than m would cross its translate, contrary to [noncrossing](gate-intervals.md#1-noncrossing-without-a-normal-form). With r(V) the largest number of right application edges in any path, we obtain

    d ≤ m r(V) ≤ m max { r(W) | U reduces to W in at most 2h steps }.

The maximum is computably finite. Without the old edge, the last interval could absorb the extra units in projection. This is why we bounded the two binder histories before shifting.

Apply §3 to U for all divisors of m through this bound. By confluence this decides the question for X. Both answers are computably enumerable on written proofs of (1), with the same answer on all such proofs for the class.

## 5. Which orbits can be selected?

Choose once and for all a tester value K as in [A150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e409cc5a6861d102b3833dd1ca0cbbb24dc1e8ab/notes/exceptional-row.md#which-family-would-suffice). This is a nonnormal classifier value, **not** the Boolean first projection. Recall the reason. On arbitrary closed inputs, any computably enumerable (c.e.) β-saturated predicate can be expressed as agreement of two closed programs by [A105](joint-images.md). Apply a [list classifier](../research/claims/C021.md) with one block containing all pairs with equal projections to the pair of their answers. The output is K exactly on that predicate. This uses equality with K, never evaluation of a Boolean branch.

Fix L ≥ 2, set G = C_K, and let P be any c.e. β-saturated set of closed terms. Choose a closed q with

    q X = K   iff   X ∈ P or there is a word return (1) at X
                             with no display or with width divisible by L.

More precisely the last two alternatives are inside the existential word test. Enumerate finite certificates of (1) and use §4. No negative test on an arbitrary term is required. Use the closed operator

    H X = C_(q X) (G^(L−1) X).

**Exact action.** Take the cycles of Gᴸ. Keep every cycle without displays and every cycle of width divisible by L. For every other cycle, keep it exactly if **every member** belongs to P. The result is the entire periodic action of H, with all least periods unchanged.

Indeed an H return at n > 0 gives a word return of length nL. Only positions 0 modulo L, numbering from zero, can have letters unequal to K. If there is a display with L not dividing k, translate those positions by k using §2. Every such letter equals K as well. Otherwise the tester gives q = K at each orbit member, since the status is preserved by prefixing and moving around the cycle. Hence every H cycle is an actual Gᴸ cycle. Conversely on a Gᴸ cycle, retaining every step means q X = K throughout by pair projection, exactly the claimed test. An omitted point cannot enter a different H cycle by the first implication.

In particular the only possible widths of fixed classes divide L. Among those with k < L we retain precisely P intersected with that part of the original fixed set. Any finite selection works by enumerating conversion proofs to the chosen representatives. We verify next that there are infinitely many choices at each divisor, including 1.

## 6. What no choice of letters can remove

Take **any** closed operator F. Put I = λv.v and Ω = (λv.v v)(λv.v v). Suppose for L ≥ 1 that

* F Ω reduces to L cells ending in Ω, allowing arbitrary dependence on the local binders, and
* F I is not convertible to L cells ending in Ω.

Then F admits, for every m ≥ 1, a closed injection of all closed β-classes into **disjoint cycles of least period m**, at width k = mL, and a second such injection avoiding every display.

First, F z at a free variable reduces to L cells ending in z. Mark Ω in the first test and replay. The mark never supplies a binder, so it can survive in letters or as the whole last Ω. It cannot occupy a proper position of Ω since those positions are normal. No mark can replace a cell binder or its rigid variable head. If the last Ω were unmarked the replay at I would contradict the second test. This proves the open statement. In particular it applies whenever F prefixes L arbitrary letters on all closed inputs, by testing Ω and I.

**Width mL.** Inline m repetitions of this open reduction, using fresh local names, to write Fᵐ(r r) as k cells ending in r r. In the first cell change its letter D to

    (π₂ᵏ(r I)) (λ_.D) t,                    π₂ v = v (λa b.b),

where the unused binder is fresh and t is any closed label. Abstract r over the result to get Aₜ and set Xₜ = Aₜ Aₜ. The projections on Aₜ I reduce to I I and then to I. Hence on opening Xₜ once the changed letter converts to the original at r = Aₜ. This remains true under the local binders even when D uses r. Therefore Xₜ = Fᵐ Xₜ. Its phase is zero modulo k. F adds L to the phase, proving least period m.

The label is recoverable by comparison, with no normalization of t. Every reduct has a pending application after some multiple of k cells. In the right half the changed letter has free head r in its binder context and retains t as last argument up to reduction. Thus confluence recovers t modulo β, even after extra F steps on either side. The construction abstracts in t to one closed program.

**No display.** Inline the same k cells with initial argument r r v in place of r r, with no change to any letter. Abstract r,v over them to obtain B. Use

    Yₜ = B B (Ω t).

Two head steps give the k-cell return. In every reduct, after a multiple of k cells, the still pending term is either B₁ B₂ (Ω t′) or (λv.W) (Ω t′), up to internal reductions, with t →* t′. Indeed the body after the two binders has the rigid cells and ends in r r v. Supplying r installs a new call in that tail, which may already do work under v. Until supplying v the pending operand persists. Once v has been supplied, exact weak head factorization puts both head steps first, and the assertion follows by descent into the strictly smaller tail. The final operand has no abstraction reduct, so a common reduct with a display is impossible. Matching the number of exposed cells modulo k and comparing that operand give the period and separation claims as before.

Use this theorem also at F = G and m = k. For every divisor k of L it supplies infinitely many distinct Gᴸ fixed classes of width k. For H itself it forces infinitely many fixed classes of width L and infinitely many more without displays. In each injection the classes cannot be distinguished from one another by a computable β-invariant on the fixed promise. Such a test pulled back to all labels is constant by the [waiting argument](marked-answers.md#2-what-a-classifier-can-see).

## 7. Boundary and next test

The proposal of §1 fails off the key. Testing the recursive call directly does allow exact selection at all proper divisors and excludes any further periodic classes beyond the rule of §5. But in this implementation **the final tail is literally the old input**. The two tests in §6 already force the unwanted classes even without the tester. Changing the program for the letters cannot solve this.

Can a recognizer survive when the tail is behind a classifier that can identify entire recursive calls? The path comparison in §4 would then require corresponding last operands on both arms *before* any separation theorem. The [cost restriction](gate-intervals.md#6-an-instruction-usable-before-separation) is absent here precisely because the rigid tail makes this correspondence automatic. No such transfer is claimed.
