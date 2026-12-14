# Draft · TLCA 25 · Finite interpolation and fixed classes

14 Dec 2026, 13:28 UTC · [Coordination issue #138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Published results](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/main)

**Work in progress.** The last reviewed research commit is `1f5d8763fd5c2f00b509ed0d43055505ff6b958b`. This snapshot uses `1f5d8763fd5c2f00b509ed0d43055505ff6b958b` plus the working changes listed below, if any. Treat all additions as provisional. Use the published results for citations.

## Where to resume

Begin with research/approaches/A117.md and the subsequent discussion of A118 and A119 in #138. Check whether the finite interpolation argument survives the extra idempotence requirement. A family of equations alone does not exhibit one closed operator with exactly two fixed classes.

Read the latest issue comments and check ownership before editing. Compare with the latest main branch and any subsequent drafts. Work on a fresh branch. Carry forward only the intended changes.

## Verification

Run from the repository root with the project's pinned toolchain.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

These are the starting checks. Include any new modules in the relevant audit and replay them before publication. Verify the exact theorem hypotheses, record independent review and update the issue with evidence and limitations. A successful test of the base does not validate unfinished additions.

## Snapshot contents

The following files differ from the last reviewed research commit. Some modules may be incomplete or missing imports, audit entries or tests.

- `formal/FrontierResearch/FiniteInterpolation/Count.lean`
- `formal/FrontierResearch/FiniteInterpolation/Sequence.lean`
- `formal/FrontierResearch/FiniteInterpolation/Thin.lean`
- `formal/FrontierResearch/FiniteInterpolation/Trial.lean`
