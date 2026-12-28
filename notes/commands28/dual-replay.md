# Replaying the diagonal coverage and size tests

28 December 2026 · [Plan](dual-plan.md) · [Argument](dual.md) · [Fork control](fork-cost.md) · [Independent reviews](../../reviews/commands28/dual.md)

Base main `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent draft #196 `e9facd83b151ece6cffa8f4fc29e5ce06950ba85`. Python 3.12.5 and Lean 4.33.1. No random choices. Run from the repository root.

```sh
LEAN_NUM_THREADS=1 python3.12 -IB experiments/commands28/dualchecks.py --build
python3.12 -IB experiments/commands28/dualchecks.py --extract Incomparable
python3.12 -IB experiments/commands28/forkcost.py
```

[Runner](../../experiments/commands28/dualchecks.py) · [Hashes](../../results/commands28/dual/checksums.tsv) · [Transcripts](../../results/commands28/dual) · [Trial edits](../../results/commands28/dual/trials.json)

The runner checks all source and transcript hashes for the Lean work, runs each input on stdin with strict diagnostics and one Lean thread, then compiles and kernel-checks the final inputs outside the tree. Extract prints one input. It also checks the source hashes and exact output of the two Python programs, with a 160 second timeout each. The early [historical run](../../experiments/commands28/historic.py) is retained with its [limitations](fork-cost.md). The corrected version is a separate file.

| Inputs | Test |
| --- | --- |
| Duplex, Diode, TwoPaths, [Incomparable](Incomparable.md) | The first attempt has an extra pair in the single-anchor proof. Diode fixes this and checks the joint kernel, diagonal uniqueness conditional on coverage, and infinite other rows. TwoPaths adds the two joins at a single extra payload. The final input bounds all common continuations at a minimum and excludes both directed reductions. |
| Unqualified, BadBox, NameBox, OldBox, [BoxBottom](BoxBottom.md) | The first independent run used an unintended template called box. Unqualified reconstructs that missing import and matches the archived diagnostic after normalizing the filename. BadBox is a separate reproduction with the call split across lines. Both open orders with the missing namespace added work. The final source uses fully qualified names. |
| [PacketDirect](PacketDirect.md), [PacketSame](PacketSame.md), [PacketTop](PacketTop.md), [OmegaPacket](OmegaPacket.md) | Independent controls on strict projection, transport, packets and an inert application. These and BoxBottom have no print commands. |
| [GlobalChoice](GlobalChoice.md), [LocalChoice](LocalChoice.md), [BoolSection](BoolSection.md), [RowSwap](RowSwap.md) | Independent selection and finite-carrier controls. The latter two do not model untyped lambda calculus. |

The three intended errors are checked as diagnostics only. Failed inputs contribute no declarations to other runs. The 10 kernel checks are on independent files including the final assembled result. No library file is installed. Numerical self-reference and the literal printing construction are ordinary arguments. The Lean results do not prove that the two proposed answers differ.
