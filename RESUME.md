# TLCA 25 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/4783c09cecb4661e1bd6909d22519ccd92f37896) · [Research issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Previous snapshot](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/187305278f57b7a9ff45eb288d7357e9f3c6057f)

Main includes the verified work through `2ea3fea5f3ec46db7983cc448f6e3f0f6af7eaf8` and supersedes the earlier draft for those results. This snapshot uses research revision `2ea3fea5f3ec46db7983cc448f6e3f0f6af7eaf8`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Verify which slots can return after feedback. Combine the SlotReturns modules with the merged A144 inventory before auditing. Test whether distinct sustained returns force infinitely many fixed classes. The total finite count above one remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Shared inventories and release notes may still need updating. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/FrontierResearch/SlotReturns/Avoid.lean`
- `formal/FrontierResearch/SlotReturns/Branches.lean`
- `formal/FrontierResearch/SlotReturns/Cancel.lean`
- `formal/FrontierResearch/SlotReturns/Change.lean`
- `formal/FrontierResearch/SlotReturns/Cycles.lean`
- `formal/FrontierResearch/SlotReturns/Demand.lean`
- `formal/FrontierResearch/SlotReturns/Fiber.lean`
- `formal/FrontierResearch/SlotReturns/Genuine.lean`
- `formal/FrontierResearch/SlotReturns/Limit.lean`
- `formal/FrontierResearch/SlotReturns/Mask.lean`
- `formal/FrontierResearch/SlotReturns/Pace.lean`
- `formal/FrontierResearch/SlotReturns/Perturb.lean`
- `formal/FrontierResearch/SlotReturns/Program.lean`
- `formal/FrontierResearch/SlotReturns/Reset.lean`
- `formal/FrontierResearch/SlotReturns/Rows.lean`
- `formal/FrontierResearch/SlotReturns/Scatter.lean`
- `formal/FrontierResearch/SlotReturns/Schedule.lean`
- `formal/FrontierResearch/SlotReturns/Selector.lean`
- `formal/FrontierResearch/SlotReturns/Units.lean`
