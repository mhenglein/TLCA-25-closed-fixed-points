# Four tests for TLCA 25

27 December 2026 · [Q001](../../research/questions/Q001.md) · [coordination](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-8127121782) · base `2d6fe3160a8816a06a16f183d0a870122a509a89`

**Open.** We have neither a closed operator with a verified finite count above one nor a proof that two closed fixed classes always imply infinitely many. All counts concern pure β. The 50/25/25 division is by primary research questions. Reviews and replay were shared.

| Share | Question | Outcome |
| --- | --- | --- |
| 25% unconventional | [Can a waiting computation force a contradiction for a proposed finite upper bound?](coding/report.md) | The simple contexts fail. Lean proves an infinite family for application trees of the specified Ω inputs. The general upper-bound question remains open. |
| 25% unconventional | [Can rotation turn a periodic orbit into another fixed class?](periods/report.md) | Rotation counts fixed points of a power. A commuting map that preserves a cycle acts on it by a phase. The finite-map tests do not represent the closed λ calculus. |
| 25% connecting results | [Can all argument-loss tests distinguish an actual fixed point from every complete history?](bridge/report.md) | A proposed conditional construction gives the same tests and, at finite count, the same web interpretations for pairwise disjoint histories avoiding all fixed classes. See the [proof supplement](bridge/support.md) and [program-index extension](bridge/indices.md). Only two internal lemmas are checked in Lean. |
| 25% counterexample | [Can two simultaneous answers be made exhaustive by a definable return?](example/diagonal-application.md) | [Pairing](example/report.md) preserves all extra solutions. A correction into the proper joint image cannot fix the rigid diagonal and even one intended pair. Lean checks the general obstruction. The application uses the existing paired-spectrum argument. |

**Next discriminating test.** Can a closed construction force a shared reader only at fixed terms while moving the rigid diagonal? A candidate must show why every arbitrary closed solution satisfies both tests and why the two advertised ones stay distinct. The history result suggests that semantic agreement across all the named models alone would leave an unresolved β question.

## Replay

From the repository root, with Python 3.12.5 and the pinned Lean 4.33.1 toolchain, run

```sh
LEAN_NUM_THREADS=3 python3.12 -IB experiments/wave27/replay.py --build
```

[Replay](../../experiments/wave27/replay.py) checks seven deterministic Python runs, eight successful Lean experiments and three intentionally retained failures. For each success it verifies the stdin output, compiles in a temporary directory, compares the axiom inventory and invokes leanchecker. The [manifest](../../results/wave27/checksums.tsv) hashes the actual source bytes and output of each experiment. For Markdown sources only the enclosed Lean input, including its terminal newline, is hashed. There is no randomness. The dependency build can be omitted on a prepared checkout. The registry reproduction script exercises the registered baseline separately.

The [probe](bridge/Probe.md), [first stage proof](bridge/StageFirst.md) and [first diagonal proof](example/DiagonalFirst.md) must fail with their archived diagnostics. They provide no proof evidence. The first stage transcript includes Lean's placeholder dependency after an unsolved goal. No positive input uses it. The original gate and rotation runs remain alongside the corrected ones. All relevant scripts and transcripts are under the four corresponding subdirectories of [experiments](../../experiments/wave27) and [results](../../results/wave27).

[Reviews and scope corrections](../../reviews/wave27/README.md) identify which arguments still require review. The branch adds no library imports, canonical claims, publications or changes to the question.
