# TLCA 25 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/dfb38dfdf4924ab1dbadea15871509a6769cb3b0) · [Research issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Previous snapshot](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/ae9973f7ebbdc10fa76d3fd61d9f0d337a27b268)

Main includes the verified work through `82eb7d7a091fa7e2fb2e2e52c49b467a7d7d08f4` and supersedes the earlier draft for those results. This snapshot uses research revision `82eb7d7a091fa7e2fb2e2e52c49b467a7d7d08f4`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Test whether the two evaluation inputs in A140 force a closed tag even when the output is buried in a computed slot. Audit SlotEvaluation against the combined inventory including A139. The finite total above one is open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/FrontierResearch/SlotEvaluation/Action.lean`
- `formal/FrontierResearch/SlotEvaluation/Change.lean`
- `formal/FrontierResearch/SlotEvaluation/Choice.lean`
- `formal/FrontierResearch/SlotEvaluation/Data.lean`
- `formal/FrontierResearch/SlotEvaluation/Detection.lean`
- `formal/FrontierResearch/SlotEvaluation/Expose.lean`
- `formal/FrontierResearch/SlotEvaluation/Hide.lean`
- `formal/FrontierResearch/SlotEvaluation/Observe.lean`
- `formal/FrontierResearch/SlotEvaluation/Pair.lean`
- `formal/FrontierResearch/SlotEvaluation/Replace.lean`
- `formal/FrontierResearch/SlotEvaluation/Return.lean`
- `formal/FrontierResearch/SlotEvaluation/Route.lean`
- `formal/FrontierResearch/SlotEvaluation/Split.lean`
