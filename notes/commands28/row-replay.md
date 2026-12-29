# Replaying the diagonal and row tests

28 December 2026 · [Plan](one-plan.md) · [Witnesses and histories](challenges.md) · [Strict comparison](four-step.md) · [Projection construction](row-images.md) · [Counterexample attempts](triple.md)

Base main `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent draft #196 `ea2172a1924202822e5b2a4ea5e5f3a1bf15b6b3`. Python 3.12.5 and Lean 4.33.1. The checks use no random choices. Run from the repository root

```sh
LEAN_NUM_THREADS=2 python3.12 -IB experiments/commands28/rowchecks.py --build
python3.12 -IB experiments/commands28/rowchecks.py --extract Fold
```

[Runner](../../experiments/commands28/rowchecks.py) · [Input and output hashes](../../results/commands28/row/checksums.tsv) · [Transcripts](../../results/commands28/row) · [Trial edits](../../results/commands28/row/trials.json)

The runner rebuilds the relevant dependencies on request, verifies each source fence and assembled input, checks exact Lean stdin output and exit status, then compiles and kernel-checks the final witnesses outside the tree. Empty logs are successful elaborations without a print command. The archived failing inputs intentionally retain their diagnostics, including any Lean recovery placeholder. Only successful checks count as evidence for the corresponding declarations.

| Inputs | Test |
| --- | --- |
| Avoid, Avoids | [Rounds](Rounds.md) after [Swap](Swap.md). First trial fails from the indentation of the successor proof. The repaired proof constructs a separate closed challenge for every depth. |
| Arms, Fold | [Comparison](DistanceTest.md) and [transport](Fold.md) appended in order. The tolerance and the row hypotheses are explicit. |
| [Index](Index.md), [Toy](Toy.md) | Independent controls for same-label repeats and an abstract two-element algebra. Neither models unrestricted lambda application. |
| [Own](Own.md), [AffineP](AffineP.md) | Independent preliminary checks of a proposed wrapper and one affine instance. See [the corrected reading](triple.md). |
| [CheckPeriod](CheckPeriod.md), [CheckRounds](CheckRounds.md) | Independent abstract rotation tests, including the distinction between row and diagonal periods. |
| General, Wrapper | [All wrappers](TripleCount.md). First use of the preliminary lemma fails at the actual association of the application. Repair and count from scratch. |
| [Split](OffDiagonal.md) | A genuine closed row with a fixed b that no positive power of the diagonal fixes. Append to Wrapper. |

The vanishing of every successful first event, scheduling, transfer of the earlier word construction and invocation of the ordinary path theorem are informal arguments. See [review](../../reviews/commands28/own.md). Nothing here establishes a finite nonsingleton or a general dichotomy.
