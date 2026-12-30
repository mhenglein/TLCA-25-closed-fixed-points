# What a switch must cost on the corrected candidate

26 December 2026 · Direct Codex D26-2108/S and M · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8103323894) · [Base 779e976](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/779e9762f19ac47d5ebc4315a6453ad8c396325a) · Q001

**The first possible change is very deep and the first three splits restrict the history of the selector. Separation remains UNKNOWN.** The unrestricted product estimate is false even with the actual one-binder shape and second argument. These are necessary tests under the hypotheses below. No new admission criterion has been installed.

## Inputs and common conventions

Use [candidate v2](../../../../experiments/dec27/swarm/LB/candidate-v2.md) at digest 7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c. Keep its actual grammar, shortlex order including malformed words, table, projected paths, gate and both terminals fixed. The previous host constructor captured a binder. Its literal witnesses are excluded. Compare [B2](../../swarm/B2/report.md) digest b86066c847e2b6b2c89378a18b33eda2551b98c910f06123a0f696f87312aed8, its [correction](../../swarm/B2/v2.md), [padded-minimum](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/779e9762f19ac47d5ebc4315a6453ad8c396325a/notes/resolution/padded-minimum.md) and [ordered histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/779e9762f19ac47d5ebc4315a6453ad8c396325a/notes/resolution/ordered-histories.md).

Assume merger and a genuine minimizing approval as in B2. Write h for the height of x, m for the height of U = u₁, d = m−h and L = h+i+2. The two budgets are p and q. Dₖ is the path A₀ then A₁ through Aₖ₋₁ inside the designated old operands. Keep the actual residuals, cancelling overlaps. At a first disagreement r in the short comparison, t counts starts of the original bottom P = B B along the same old chain, with the first start numbered one. The controller, height, residual, free-delivery and noncrossing arguments used by B2 remain dependencies. The price estimates here do not establish those premises.

## 1. The index covers the stated charge for arbitrary budgets

Let a be the application count of the endpoint, s the list of application counts of the p written left sources, S their sum and G the product of 4sⱼ+1. A binary application tree with additional unary nodes has one more variable leaf than application nodes. The two application bits and at least three bits per leaf give at least 5b+3 bits for a term with b applications. The two unary headers take p+q+2 bits. Count c, x, every source on both arms and the endpoint, even for empty paths. Thus

    n ≥ 5S + 5a + 4(p+q) + 11,       i+1 ≥ 2^n.

The second inequality follows by counting all shorter binary words. The previous-index rule can only increase i. It holds without using the extra padding through eight rounds. Reviewing the controller text confirms that 'inc' lists words little-endian, 'bits' reverses them and 'seek' always advances the lower limit by one after consuming an index. This is a source review of the schedule. The full interpreter is unverified.

Put H = G²(a+1) · 2^(4a+3(p+q)+9). The per-source bound (4b+1)² ≤ 2^(5b) follows by induction since increasing b by one grows the base by at most five. Now a+1 ≤ 2^a and 2p+q+1 ≤ 2^(p+q+1), giving

    H (2p+q+1) ≤ 2^(n−1) ≤ i.

This covers the B2 no-switch bill m(2p+q) when the asserted cut gives m ≤ G²a. At a switch the required floor and serial clock instead give

    r+i+1 ≤ d+t,      8t+lost ≤ rp+7,      d ≤ p.

Combining yields 8H < r. There is no upper bound on the height of a shortest reading in these inequalities. In fact for p>8 the arithmetic alone permits r = ceil((8(i−d)+1)/(p−8)), t=r+i+1−d and lost zero. This last example satisfies the inequalities only. It does not construct terms.

[charge.lean](../../lean/direct/schedule/charge.md) checks the general product, bill and strict lower bound from the bit, index and clock hypotheses. [controls.py](../../../../experiments/dec27/direct/schedule/controls.py) independently evaluates the numerical formulas for 131,056 combinations of binary source counts and chosen endpoint and right budgets, plus six boundary and unbalanced cases up to 50,000. These are numerical tests only. [Output](../../../../results/dec27/direct/schedule/observations.md#out-3).

## 2. A more precise growth law

Use original-letter mass, counting letters inside brackets, with each fresh label of mass one. For these words mass equals twice the bracket count plus one. A redex with application mass a₀, binder b₀, and use v adds v+b₀ at an inserted root and a₀+b₀ at the result. If the result itself is just the substituted variable both contributions apply.

Let l and r₀ be the current left and right B binder masses at one start, and use C for nonnegative contributions from the interiors of the two decorated halves. Values denoted C can differ between lines. They do not include either half's root mass. Follow the actual next old slot, excluding the independent far-right terminal.

1. Contract B B. The B in B M and the B waiting as the second x receive b = l+r₀+C₁ and b′ = l+r₀+C₂. The root result prefix goes to the outermost application to x x.
2. Contract B M. The head M receives b plus an interior charge. The **application to M M serving as the decoder's discarded r argument** also receives b, via the result prefix of B M. This latter contribution persists even if that argument reduces internally.
3. The first two selector steps carry the head charge through the two inner lambdas. The last step returns its bound argument d. Its binder charge is used **twice**, once in the inserted argument prefix and once in the result prefix. The returned D therefore has mass 2b+C₃.
4. The j supply carries that mass to the next binder. The discarded r supply adds the saved result prefix from step 2. The s binder has mass 3b+C₄. Substituting at each s in the unguarded s s gives a child binder of mass 3b+b′+C₅. With distinct left and right constants this is

       l′ = 4(l+r₀)+c₁,     r₀′ = 4(l+r₀)+c₂.

The s s site is neutral before substitution. Restoring an identity guard around an application never opens the old B B. The two pending supplies t,u discard their own arguments, and their prefixes land outside the pair. Internal B structure is normal. After the first start the two new halves copy the same original right interior, with prefixes only on their roots. Thus on subsequent complete openings the two interior constants are fixed. In particular total mass follows an eightfold affine recurrence. The lower bound needs only nonnegative constants, without their constancy.

The [reference replay](../mass/report.md) found charges 9, 88, 720, 5776 on the selected P binder, so original-letter masses are 19, 177, 1441, 11553. The latter obey M′ = 8M+25 on the three measured transitions. The measured generic fourfold upper estimate fails. This control uses the finite filler. No assertion about minimality, approval or a genuine collision follows from it.

For the t-th actual start the operator mass is at least 8^(t−1). In B2's distinct sequence M₀,…,Mⱼ of ancestors across splits, M₀ ≤ G and j ≤ r−1. With the floor bound this gives

    ∏ₖ₌₁..ⱼ Mₖ/(8Mₖ₋₁) ≥ 8^(i−d+1)/G.

Here G < 8^(i−d+1) follows already from §1 and d ≤ p. This strengthens the necessary excess in B2 test 4. A single opening and a projected grid split are **different operations**. The formula for one opening gives no eightfold upper bound on a split. The control demonstrates why charging by a constant per split without an allowance for fixed offsets is unsafe. [opening.lean](../../lean/direct/schedule/opening.md) checks the recurrence algebra with explicit offsets, iteration and the necessary existence of a factor above eight given the listed hypotheses. The label semantics are ordinary reasoning.

## 3. A finite set of possible histories for an internal mark

Mark the first binder of M inside the right B at the bottom of a least reading of U. Start with distinct ordered labels on x, travel by B₀ to U and then take that reading. Compute the finite set of suffixes of the operator words selected on D₃, also with those fresh labels on x. Use whole-word suffixes at the outer level, retaining bracket interiors. The following proposed necessary test concerns the marked word μ, independently of the huge depth of a possible switch.

* The endpoint of D₃ contains three successive prescribed fields and u₃, a reduct of U. Its height is at least min(L,m+3)=m+3. Here d≤p and i≥p+1 follow from the literal size bound. At the residual corner with the short reading, zero, one or two old starts could be completed to a reading of depth at most m+2 by the B2 opening argument. Hence at least three actual starts occur along that chain. The comparison uses the whole short path from x, including B₀. It does not reset labels at U.
* At the first opening the right B is supplied via the second x to s. Its two copies at s s carry the same interior μ. At the **second** opening, the left of those two halves supplies M to B M. Substitution prefixes the root of this M when it becomes the head of M M. Its word therefore ends with μ. That selector must contract before the third old start. As an operator in a projected selection its full word is the word of an actual selected operator in D₃.
* Thus μ is in the finite set above. Its mass is at most G³. For the latter bound, D₁ costs at most G per selected operator. Project Dₖ over B₀ to get the nested A₁ through Aₖ from U. With fresh labels at U each selected word has mass no larger than before, since restoring the B₀ labels replaces each letter by a nonempty word. Instead restoring the U labels from A₀ costs at most a factor G. Prepending A₀ gives the induction for Dₖ₊₁.
* The marked word stays unchanged on any further selected old openings since only the roots of the supplied B copies gain prefixes. The same applies when reversing the ordinary tail choice. At a first switch into a print, the corresponding occurrence on the actual joined continuation must have this same history under the labels inherited from Dᵣ. This constrains a specific reading at the comparison, not every literal P in the print.

[selector.py](../../../../experiments/dec27/direct/schedule/selector.py) checks the second selector suffix on the finite template with 0, 1 or 7 extra initial identity redexes at the marker, four choices of guard restoration and optional work on the separate tail. All 24 cases passed. The first selector in each control has the wrong origin, as expected. [Output](../../../../results/dec27/direct/schedule/observations.md#out-5). The finite template does not run the installed controller.

**Open step.** A raw printer started independently need not have the same labels as the printed occurrence reached through the actual prescribed path. The continuation argument supplies no bound for this discrepancy. Inferring an exclusion from a fresh print price would silently require the missing comparison of histories. Look next for a reason the first print on a genuine minimizer cannot supply a marked word from the D₃ set on its actual continuation. Altering approvals to require unrestricted pointwise dominance would reopen the infinite-row obstruction.

## Provenance

Lean 4.33.1. From formal/ with matching imports the shared two-slot helper ran `LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin` separately on [charge.lean](../../lean/direct/schedule/charge.md) and [opening.lean](../../lean/direct/schedule/opening.md). See [charge readback](../../../../results/dec27/direct/schedule/observations.md#out-2) and [opening readback](../../../../results/dec27/direct/schedule/observations.md#out-4). Axioms are propext, Classical.choice and Quot.sound. The first price proof attempt incorrectly passed the implicit exponent explicitly. Its source and diagnostic are retained. The final checks passed. Python 3.12.5, deterministic, `python3.12 -IB controls.py` and `python3.12 -IB selector.py`. No clean-checkout reproduction run, builds or repository changes. All findings are local pending independent review and integration.

## Independent objection and response

The [selector reviewer](../../../../reviews/dec27/direct/selector-review/review.md) accepted the local calculation conditionally and flagged two precise requirements. The following clarification has not itself received independent review.

1. For the cutoff, §1 implies i ≥ H(2p+q+1) ≥ p+1. As d≤p this proves i−d≥1 and L≥m+3 on the specified schedule. This would require a separate check on other schedules.
2. Use **the residual rectangle itself**, never an arbitrary common reduct. Fix the complete short path S through B₀ and the recorded least reading. Its endpoint V has m selected old fields and an unopened P. In the rectangle of S against D₃ the edge leaving V consists solely of the projected D₃ selections. Height at the far corner is at least m+3 because the other edge begins at the D₃ endpoint. Restrict the V edge inside the selected closed old operand in each of the m fields. No exterior prefix can replace either half through these barriers. If that projected path has fewer than three old starts, completing any partially opened levels gives a reading of depth at most m+2 from the corner, contradicting the lower bound. The completion is only used for this contradiction. No contraction made during completion is counted as a selected operator. All work in S that built the original M history is already included in μ at V. The operator word of the selected second opening's first selector on the edge out of V is equal to its ancestor word in D₃ by labelled projection. This is what puts the whole earlier μ in that suffix. It does not require each earlier step of S to have been selected by D₃.
3. For the longer comparison, keep S unchanged and extend that same rectangle by the remaining columns of Dᵣ. The bound 8H < r allows this prefix. On the V side, continue the distinguished old reading, choosing the copy of the right half that passes via the second x to s, then the right s. The selector used earlier was a different copy. The continuation lemma of weighted-trials §2 and the ordered-prefix rules of ordered-histories §1 are hypotheses here. They leave the interior M word unchanged. At the first disagreement the short-side selected pair occurs at a print position on the prescribed side of this very corner. Complete any pending old openings on the short branch by its preserved reading. The common corner has identical ordered labels on both derivations, and any extra steps from it are taken identically. Thus this argument predicts **one marked continuation of that matched pair**, with the label inherited from x. It makes no claim about arbitrary continuations chosen in advance, the unlabelled payload alone or a fresh run of the raw program. Without the specified selected rectangle and continuation properties the last inference is pending. No new separation result is inferred.

See also the [varied-label follow-up](../mass/followup.md). In the reference eight-step candidate path the r step restoring guards is round 5, followed by s at round 6. The follow-up prose misnumbers the former step. The script and recorded selections use the correct order. The artificial label changes there occur at B roots. Arbitrary perturbed bracket and letter counts need not obey the single-origin identity. The unperturbed calculation is unaffected.
