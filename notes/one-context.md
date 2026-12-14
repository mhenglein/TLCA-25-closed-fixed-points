# One context for a chain between data

14 December 2026 · [Issue 133](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/133) · base `f5db3b5a664d4cc836ae257094bc1d00fe4c83d9`

## Route before implementation

Work with [C016](../research/claims/C016.md) at n = 1 for **any** exact classifier, under [closed untyped β](../research/problem.md). Use both laws. Keep [Q001](../research/questions/Q001.md) separate. A counterexample to a necessary property for all classifiers would exclude this route only.

1. Examine an arbitrary directed change s to t in closed contexts. Allow β and application and chains of changes. Can all steps of any such derivation between data be made by one closed function at s and t? Use the return on every intermediate term, including off-image and unsolvable terms. Try to combine two changes using an operation with identity at the common answer as in [A062](open-labels.md#7-consequences-and-controls). Check whether the identity and the function can be chosen simultaneously for different inputs.
2. Compare with reversible equations, including an interchange of s,t by a closed term and the two separate anchor equations of [A087](theory-return.md). Check the consequences for simultaneous tests, iterated changes of raw arguments and extraction of actual representatives. Use [A074](raw-change.md) and the [universal sequence](zero-return.md) to test any proposed uniform strengthening.
3. Try to find an unavoidable failure of a single change on the data or a classifier supporting all the changes and the laws. Start with Ω changing to Ω I twice. Compare what one application can do on raw terms with what it must do on the classified pair. Test rigid endpoints, the diagonal, proper pairs, reversed orientations and constant examples. Record proof, failed inferences, exact hypotheses and the remaining question.
4. Formalize stable implications with one Lean worker, separate outputs, statement and axiom readback and kernel replay. Distinguish the ordinary existence of the A062 operations, conditional Lean results and any bounded computation. A bounded miss is UNKNOWN.
