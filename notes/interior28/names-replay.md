# Replaying the tests on names of operators

28 December 2026 · [Plan](names-plan.md) · [Argument](names.md) · [Review](../../reviews/interior28/names.md)

Base main `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent draft #196 `764d1a2a9fe37abeb8af30bf6a010226e33fa640`. Python 3.12.5 and Lean 4.33.1. Deterministic, no seeds. Run from the repository root.

```sh
LEAN_NUM_THREADS=1 python3.12 -IB experiments/interior28/nameschecks.py --build
python3.12 -IB experiments/interior28/nameschecks.py --extract BinderHead2
```

[Runner](../../experiments/interior28/nameschecks.py) · [Hashes](../../results/interior28/names/checksums.tsv) · [Transcripts](../../results/interior28/names) · [Earlier inputs as edits](../../results/interior28/names/trials.json)

The runner checks each original stdin input, exit code and transcript, hashes all the fenced Lean sources and reconstructed inputs, and compiles the final inputs and runs leanchecker outside the repository. The extract option emits a complete input. No new library module is installed.

| Input | Result and boundary |
| --- | --- |
| [Square](Square.md) | Independent calculation at the level of functions. No print command, so the transcript is empty. |
| Whole | Initial successful zero uniqueness, rigidity of Ω with a second anchor, and the family test. |
| BinderHead | The added test lacks a target type for the weakening map. Expected failure. |
| BinderHead1 | The first rewrite chooses a different substitution occurrence. Expected failure. |
| [BinderHead2](BinderHead2.md) | Fix the target type and use simplification on both occurrences. Kernel check on all the operator results. |

Recovery placeholders in the two failed transcripts play no role in the successful results. The fixed point property of precomplete numberings, range theorem application, finite searches, numerical self-reference and spine depth corollary are ordinary arguments. The restricted tests do not decide [TLCA 25](../../research/problem.md).
