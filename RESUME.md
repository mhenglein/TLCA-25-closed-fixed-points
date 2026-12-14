# TLCA 25 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/74936bfee51955bba7920facd127edee8980ebc0) · [Research issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Previous snapshot](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/da02b5c6fe652a142e6850a78798d0fb930c6fe2)

Main includes the verified work through `b52cf55f94a2ae902303dd05282c295b3309c714` and supersedes the earlier draft for those results. This snapshot uses research revision `d8dd4c3bc6e42fc587cf0584a4143ee345251ce1`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

A134 separates two anchors on data but permits infinitely many extras. Test the diagonal obstruction for pointwise limits of settled interpolation runs on every copied input. Rebuild both combined audits including A129 and A133. Reconcile the ledger before integration.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/AxiomAudit.lean`
- `formal/FrontierResearch/InterpolationKernel/Bounds.lean`
- `formal/FrontierResearch/InterpolationKernel/Compose.lean`
- `formal/FrontierResearch/InterpolationKernel/Diagonal.lean`
- `formal/FrontierResearch/InterpolationKernel/Gate.lean`
- `formal/FrontierResearch/InterpolationKernel/Limit.lean`
- `formal/FrontierResearch/InterpolationKernel/Matrix.lean`
- `formal/FrontierResearch/InterpolationKernel/Plain.lean`
- `formal/FrontierResearch/InterpolationKernel/Print.lean`
- `formal/FrontierResearch/InterpolationKernel/Read.lean`
- `formal/audit.json`
