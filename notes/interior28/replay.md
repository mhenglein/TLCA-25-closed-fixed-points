# Replaying the internal-row tests

28 December 2026 · [Plan](plan.md) · [Raw phases and example](retract.md) · [Finite returns](returns.md) · [Review](../../reviews/interior28/readback.md)

Base main `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent draft #196 `dd03467a8d1c62dfc3e2c88f7a8a8910661e5a56`. Python 3.12.5 and Lean 4.33.1. No random choices. From the repository root run

```sh
LEAN_NUM_THREADS=2 python3.12 -IB experiments/interior28/phasechecks.py --build
python3.12 -IB experiments/interior28/phasechecks.py --extract Phase
```

[Runner](../../experiments/interior28/phasechecks.py) · [Input and output hashes](../../results/interior28/checksums.tsv) · [Transcripts](../../results/interior28) · [Trial edits](../../results/interior28/trials.json)

The runner checks each original input on stdin with strict diagnostics and one Lean thread. It checks the hashes of all source fences, full assembled inputs and transcripts, compares exit codes and output, then compiles and kernel-checks the final five inputs outside the tree. The extract option emits one complete input. No repository Lean file is installed.

| Inputs | Test |
| --- | --- |
| [Raw](Raw.md), [Small](Small.md), [Shadow](Shadow.md) | Raw phase obstruction, support control and independent tagged control. Shadow runs without a print command and has empty stdout. |
| Phase | Join [ExactFamily](../commands28/ExactFamily.md), [Together](../commands28/Together.md) and [Example](Example.md) for a single closed F with the stated properties. |
| Probe, ProbeList | Initial library name checks. The archived unavailable names must produce their original errors. |
| Bounds, Bounded, [Local](Local.md) | Original argument leaves the impossible inequality m+1 ≤ m open. The next check closes it and weakens coverage to the initial segment for the repeat theorem. Local uses this weaker premise for the injective conclusion as well. |

The expected diagnostics test the recorded failed states. Lean's recovery placeholder in a failed transcript is not used by any successful input. The [finite action](returns.md#3-a-finite-action-on-full-images), its simultaneous realization, totalizers and the invocation of the ordinary path theorem are informal. These checks do not decide [the full problem](../../research/problem.md).
