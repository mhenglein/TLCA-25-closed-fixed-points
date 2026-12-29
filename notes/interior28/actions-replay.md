# Replay the paired observations, horizons and offsets

28 December 2026 · [Plan](actions-plan.md) · [Finite tests](actions.md) · [Infinite histories](offsets.md) · [Review](../../reviews/interior28/actions.md)

Base main `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent draft #196 `068ddb6d82913656445ea50b458cead633964cdd`. The inputs are deterministic. Python 3.12.5 and Lean 4.33.1 on arm64 macOS. Run at the repository root.

```sh
LEAN_NUM_THREADS=1 python3.12 -IB experiments/interior28/actionchecks.py --build
python3.12 -IB experiments/interior28/actionchecks.py --extract TransferFuel
```

[Runner](../../experiments/interior28/actionchecks.py) · [Manifest](../../results/interior28/actions/checksums.tsv) · [Transcripts](../../results/interior28/actions) · [Input differences](../../results/interior28/actions/trials.json)

The three complete inputs are [LitRen2](LitRen2.md), [LateShift2](LateShift2.md) and [RankEnd](RankEnd.md). Earlier and independent inputs are reconstructed by line edits, with exact source and transcript hashes for every test. The second command prints any one of them. The runner compares all transcripts, checks diagnostics on rejected inputs, compiles the final checks in temporary directories, and runs Lean's kernel checker there. No library file is added. Successful proofs with printed axiom reports use at most propext, Classical.choice and Quot.sound. The four short reviewer controls without reports have empty successful transcripts. Diagnostics in failed inputs are records of proof development and cannot establish a refutation.

| Tests | What was learned |
| --- | --- |
| Action through Action5 | Corrected the subRed namespace and the rigid equality call. Exposed the open head, forced the terminal, then counted both lengths with closed cancellation. |
| CovStep, CovBlind, CovProbes, CovFour, CovHeight | Corrected a product constructor and an iteration hypothesis. From a covered power obtained the two-row obstruction and equality of lengths between inputs. |
| LateShift, LateShift2 | Corrected the specialization of the induction step. A different singleton for every finite time limit. |
| CleanLoop, CleanEta, CleanEta2, CleanRead, CleanOp | Tested expansion at the variable, removed a redundant generalization, and identified the literal Curry operator under the Curry premise. |
| CleanMax, CleanOpen, CleanOpen2 | Combined tests, replaced a missing natural-number induction by proof induction on the inequality, and passed the open test. |
| Lit, Lit2, LitRev, LitRev2, LitHalf, LitRen, LitRen2 | Corrected a shadowed name, the maps from Empty, and a polymorphic darkness argument. Visibility reflects back through partial expansions and survives closed weakening. |
| RiseStep, RisePath, RiseTag, RiseBound, RiseBound2 | The first stamp used a binder. Fixed a reserved identifier and equality orientations. The calculation of offsets was valid, but left a scope issue in transfer. |
| RiseMatch, RiseMatch2, RiseMatch3 | Repaired copying and the reduction field in the replay relation. Retained as a control with the first stamp. |
| Rank, RankStamp, RankHalf, RankHalf2, RankFuel | Switched to Ω Ω. Corrected the free-name test by specifying the missing name and abstracting the argument before constructor elimination. Both demanded guards checked. |
| RankMove, RankRaw, RankCode | Transferred exact displays, used the induction on earlier print levels, and checked the equality criterion in both directions. |
| RankPick, RankPick2, RankPair, RankPair2, RankEnd | Fixed names and generalization for support and reading under binders. Connected the raw interface and the emitter. |
| HeadsOne, HeadsTwo, HeadsProbe | The first duplication control, explicit Ω failure, and the single rigid head control. |
| ControlRaw, TransferFuel | Negative control for the abstract relation and separate replay of the two halves and arbitrary prefixes. |

53 inputs, 36 successful including 11 kernel checks, 17 expected diagnostics. Limits are logical hypotheses on readings, equations and covers, with no search cutoff or random seed. The test scripts do not attempt to discover an H or classify all its closed fixed points.
