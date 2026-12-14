# One additional equation for a list of labels

14 December 2026 · [issue 121](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/121) · base `e1e1c6e0375402dc161f81149f4854e544c414ae`

## Route before implementation

Work on [C016](../research/claims/C016.md) for n = 1 in the
[original calculus](../research/problem.md). Start with an arbitrary
exact classifier and its first return on data. Test the
[two-label intersection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/93ccb32c5cc929f0588e6a10b08834097d44d3e5/notes/theory-return.md#2-a-test-without-slot-encodings)
without assuming a list implementation, an algorithm choosing compatible
answers, or a second return. Compare the two distinguished labels with
four labels closed under reversal.

Try to prescribe arbitrary computably enumerable identifications of
answers with **one** added equation, while keeping raw arguments apart.
Use a stream of equations that can stop at the first unsupported proof.
Check whether a finite stop can be realized in β, including both
orientations, odd loops, old edges and proof searches with no answer.
Test the distinction between a failure in an extension and a failure
in β. Seek a contradiction for all classifiers or a closed realization.
Check the old positive and negative controls and all-input counts.
Separate ordinary proof, Lean statements with their assumptions and
bounded evidence. Bounded failures are UNKNOWN. Keep
[Q001](../research/questions/Q001.md) separate.
