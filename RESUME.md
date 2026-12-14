# TLCA 25 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/a502eb01f5a9d47bbecfdf7a8b2d610fba968819) · [Research issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Previous snapshot](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/9c8105ea4f3c8aaaa3f9bbb7fb7869b52e74920d)

Main includes the verified work through `7e0af7ce256b8364a4c3f82e60857567e73f42f2` and supersedes the earlier draft for those results. This snapshot uses research revision `d0db9665710d0797ab5568b8747a056d0683050b` and selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Main includes A122, A124 and A125. Check the A126 finite-word bound against both substitutions, then verify what the infinite-stream control rules out. Rebuild the combined audit including the two-coordinate and periodic contributions. Reconcile the PLAN, STATE, registry and index from the research branch before integration. The original count is open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/AxiomAudit.lean`
- `formal/FrontierResearch/FirstUses/Enclosure.lean`
- `formal/FrontierResearch/FirstUses/Labels.lean`
- `formal/FrontierResearch/FirstUses/Rows.lean`
- `formal/audit.json`
- `notes/first-uses.md`
- `research/approaches/A126.md`
- `reviews/A126.md`
