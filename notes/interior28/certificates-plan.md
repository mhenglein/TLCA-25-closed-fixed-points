# Can we compare old inputs without agreeing on their position?

28 December 2026 · P28 · [Issue #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8161951867) · [Second test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8162602938) · [Proof](certificates.md) · [Mixed outcomes](mixed.md) · [Checks](certificates-replay.md)

## Target and route

The [offset theorem](offsets.md) still used the ordinary argument about the locations chosen on two histories. Can the kernel check the needed comparison on the literal open lists? The aim is to constrain a common program even when just one output has a specified infinite history. An observer which has to work on all powers must account for such histories.

1. Store a call with its original input. Use the tracking lemmas for the literal C021 list to obtain a smaller join of the old inputs or of one old input with a print. Pay for a print by the size of the common **result**. A bound on the number of steps to it would not do.
2. At a displaced input test the claim that it can never acquire a display after substituting for its local free names. The first possible failure is inside the half of the generator where the two newly bound names can be filled to start it again. Test that substitution explicitly.
3. Derive the condition on every pack reduct from one prescribed weak head path and the certificates actually checked by the decoder. Test an arbitrary constant print of Ω as a negative control. Verify low levels, the guard convention and the exact first join. Do not rely on any test designed to reject positive finite choices.
4. Given a single program, compare one offset with arbitrary depth at another operator, then try a positive period of any length. To test recovery of the original payload, let it contain a call on the argument. Compare with a normal closed payload.

Stop each question at a proof, a witness against it or five inconclusive variants. Two independent tasks cover the bounded list comparison and the literal printing step. The parent joins them, checks assumptions and runs strict Lean inputs. Keep failing trials and repaired inputs. No integration into the formal library.

## Boundary with adjacent work

[The check on fresh arguments](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8162105697) concerns applications to another call. [C0](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8162384130) changes the action on the points at which programs are evaluated. Here the points are the same guarded operators as before, and the second output need only belong to the images of their powers. There is no stipulated action on a pair. The residual question is whether *one* operator can make simultaneous readability necessary at its fixed classes while avoiding the other outputs.
