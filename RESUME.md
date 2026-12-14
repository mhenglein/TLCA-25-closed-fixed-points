# TLCA 25 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/578ff7a7d135b590538887f32ee0fb06763d5d8e) · [Research issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Previous snapshot](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/31d7531f4e819d55678e0fb592d8d0c9f5093a53)

Main includes the verified work through `5f512e6c3576ddf413b6e29cc8ac9235263f3ab2` and supersedes the earlier draft for those results. This snapshot uses research revision `94d69cdadfeffae57f70d08482bb745ab08fcda7` and selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Test the A122 bounded-answer condition on common zeros and check the precise C016 assumptions. Rebuild and audit the added OrdinaryLimits modules with the A120 entries retained. A123 separates pointwise approximation from a single closed realization, and a new finite count remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/AxiomAudit.lean`
- `formal/FrontierResearch/OrdinaryLimits/Ground.lean`
- `formal/FrontierResearch/OrdinaryLimits/Main.lean`
- `formal/FrontierResearch/OrdinaryLimits/Switch.lean`
- `formal/FrontierResearch/OrdinaryLimits/Transfer.lean`
- `formal/FrontierResearch/OrdinaryLimits/Width.lean`
- `formal/audit.json`
- `notes/ordinary-limits.md`
- `research/approaches/A122.md`
- `reviews/A122.md`
