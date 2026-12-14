# A common fixed point for two different identities

14 December 2026 · [Issue 136](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/136) · base `bec5e6324015b2217d057599708d05353779ccd4`

## Plan before implementation

Test [C016](../research/claims/C016.md) at n = 1 for arbitrary closed classifiers realizing the exact kernel in [pure β](../research/problem.md). Seek a contradiction of the return laws or a construction satisfying both. Keep [Q001](../research/questions/Q001.md) separate.

1. In the [A098 response test](../research/approaches/A098.md#a-test-that-does-not-assume-the-list) a common left zero can make all answers constant. Try to enforce a specific answer at an identity of the operation by changing the operation **after** determining a fixed class. Derive the necessary free-variable equations from [A062](open-labels.md#7-consequences-and-controls). Check syntactic β under the fixed point operator. Equality on closed arguments alone is insufficient.
2. Test both orientations and both fixed data. Examine the two raw probes with and without distinct projections. Seek a parameter choice that forces a response away from every exceptional block, and impose any consequences of a single choice at different targets. Try to force a contradiction by varying the operation or target, including the case of an absorbing element.
3. Check constant and projection controls, the original unmodified test, data versus all closed fixed inputs and the case of a proper two-cycle. Prove stable statements in Lean using one worker. Check statements, axioms, replay and reproduction. Separate ordinary results, conditional Lean results and any bounded UNKNOWN. Record failures and the remaining step.
