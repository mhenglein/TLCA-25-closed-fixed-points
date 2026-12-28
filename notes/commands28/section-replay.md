# Which fixed points survive selection?

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8148201952) · [Plan](sections-plan.md) · [Main argument](sections.md) · [Independent tests](../../reviews/commands28/sections.md)

Use the same closed terms in the final statement. The test about selection is distinct from the number of fixed classes of a feedback operator. In particular a section only on the classifier image is enough for the positive implication in [the main argument](sections.md). Independent tests of curried comparisons are recorded in the review, including the limits of their initial verdicts.

## Reproduction

Base main `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent draft #196 `02d9b2841d65ca6424f8ddfc0f0fdc2e50ccefab`. Python 3.12.5 and Lean 4.33.1. From the repository root run

```sh
LEAN_NUM_THREADS=3 python3.12 -IB experiments/commands28/sectionchecks.py --build
python3.12 -IB experiments/commands28/sectionchecks.py --extract Together
```

[Replay](../../experiments/commands28/sectionchecks.py) · [Manifest](../../results/commands28/sections/checksums.tsv) · [Outputs](../../results/commands28/sections)

The first command verifies the source and transcript hashes, checks each input on Lean stdin, then compiles the final inputs outside the tree and checks them with leanchecker. Each displayed source has its own hash. The full concatenated input hashes are in the manifest. No random choices. The first compilation required building the dependency ClosedChoices.Main. Use the build option to prepare a fresh checkout.

| Inputs | Test |
| --- | --- |
| NoCancel, [NoFamily](FirstFamily.md) | Reconstruct the reported omission of cancellation under a binder. Require the exact type error. Lean's recovery axiom occurs only in the negative transcript. Repair and check the arbitrary marker argument. |
| ImageTrials, [ExactFamily](ExactFamily.md), [Together](Together.md) | Preserve the first exploratory input with nine unused simplifier warnings, the cleaned input, and the final combined witness. Only ImageTrials runs with warnings enabled but nonfatal. |
| [Selector](Selector.md), [Wrapped](DoubleMarker.md) | Section existence and two marker tests. Their empty stdout transcripts record successful elaboration without axiom-print commands. |
| Force, [OnImage](Selection.md) | Append the selector and selection arguments to [Shape](Shape.md). Force stops before the last generalization to restricted domains. |
| [Domain](Domain.md) | Independent image restriction, actual packet instance and stored-parameter test. |

Final kernel inputs are NoFamily, Together, Wrapped, OnImage and Domain. Read the [actual theorem](Together.md) for the scope of the exact classifier result. No proof here formalizes the general spectrum problem.
