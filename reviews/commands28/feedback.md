# Checks on feedback

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8145657473) · [Calculations](../../notes/commands28/feedback.md) · [Later restriction](../../notes/commands28/permanent.md)

## 1. Independent projection check

The first investigator tested whether a proof of V k z = z suffices to lift z. The [Lean input](../../notes/commands28/Shape.md) assumes the feedback equation and only the implication from fixedness to the marker. It projects every fixed X to L X in S(V k), proves X = ⟨L X,k⟩ and proves the precise test for a given candidate. The reduction gives 1 ≤ |S(H)| ≤ |S(V k)|. In particular with two old classes either one or both could remain according to these bounds.

The first potential error was to use the marker because the candidate was allegedly fixed before proving the second component. Solving the second equation for w only gives H ⟨z,w⟩ = ⟨V w z,w⟩. The equality at k need not be the equality being used. The section calculation in [the main note](../../notes/commands28/feedback.md) resolves this for uniform choices.

For V = K we have V w z = w. Every fixed X has both coordinates k, and self-application to H supplies one. Thus ⟨k,k⟩ is fixed. Merely failing to reduce its marker expression in isolation would have provided an incorrect negative answer. The first seven checks precede this control. The eighth, projectionControl, includes it. The [own-parameter argument](../../notes/resolution/own-row.md) and [prescribed counts on combinators](../../notes/resolution/canonical-spectrum.md) do not supply a proof at an arbitrary remaining class.

A suggested finite table took a distinguished marker on fixed inputs and fresh values elsewhere. An injective pairing on one nontrivial finite sort is impossible by cardinality. A two-sort table with a repeated rejection value only checks the predicate at the marker. Neither table alone checks the literal C021 kernel or supplies closed λ-terms. [The stronger question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8147197980) also asks that simultaneous recursive systems have solutions.

## 2. A separate diagonal attempt

In this test use C(h,X) on two arguments, by currying the unary version on a pair. Tie H by self-application with first component V w z = C(H,⟨z,w⟩). At a literal pair X = ⟨z,w⟩ its equation reduces to

    H X = ⟨C(H,X),C(H,X)⟩.

For arbitrary X first use its fixed equation to get a pair representative. The diagonal calculation is then valid by congruence. Fixedness implies X = ⟨k,k⟩. Self-application to H gives existence, so this is the unique fixed class. The [two direct Lean checks](../../notes/commands28/Diagonal.md) take the displayed diagonal equation as a hypothesis. The general equation need not be diagonal on arbitrary non-pairs. The ordinary argument explains why those two checks apply at a fixed point.

The independent tests were as follows.

1. For a list equating all diagonal pairs the condition is equality of the two arguments. This is a different predicate from h X = X. To test fixedness this way the arguments would have to be h X and X. Equal nonfixed comparisons could then arise at different original frames.
2. Any uniform section s of V produces a fixed pair by solving (3) of the main note, so s k = k. For arbitrary y with V k y = y the equation gives only H ⟨y,k⟩ = ⟨y,y⟩. Showing y ≠ k would indeed give a loss. It remains unproved.
3. The original source frame (I,Ω) is already fixed. A repaired source (K,I) is nonfixed because K I has normal form λb.I, different from I. Let a denote its image. Adding a link to the frame (H,⟨a,k⟩) forces V k a = a, but if a = k the target is precisely a fixed frame. This change may destroy the required kernel. Even if both frames were rejected, the original one-block kernel requires equal input frames for equal outputs off the block. The extra link must be justified independently.
4. An injective wrapper of the classifier preserves its existing distinctions. It does not resolve the circular determination of whether the two underlying components are distinct after adding the link.
5. The proposed special branch searched in parallel for a fixedness proof or for proofs that the live arguments were the distinguished exceptional frame, and returned I or K respectively. **Retracted.** A procedure on syntax could perform these searches. Applying a closed term to live h,X does not give it their syntax. An unsuccessful wait is still a term in the β model. There is also an independent contradiction. If all fixed frames have image I but even one other frame has image K, [the permanent subterm theorem](../../notes/commands28/permanent.md) forces I to have no recurrent representative, impossible since it is normal.

Freeze the direct-link and normal-output attempts. None constructs an additional class for the total installation. The possible existence of a failed lift for a genuinely nonnormal value remains open. The [scripts and transcripts](../../notes/commands28/feedback-replay.md) retain the checks independently of this edited summary.
