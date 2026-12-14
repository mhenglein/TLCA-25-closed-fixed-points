# TLCA 25 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/fd6cb8dc3a957db0ac7093683661248bb510847c) · [Research issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Previous snapshot](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/3c1ff69aead2f28c5164b65a1b6429d7519d303e)

Main includes the verified work through `c5a7c30f02aebff3432bd05e0ed3d2c4baf9a766` and supersedes the earlier draft for those results. This snapshot uses research revision `c5a7c30f02aebff3432bd05e0ed3d2c4baf9a766`. This draft now matches the published research. Earlier work is preserved in the branch history.

## Where to resume

A138 realizes every positive finite count on the restricted family only. Test whether the surviving representatives from A137 can coexist with a single closed return on data and inputs built from the return itself. The full count is open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

The previous draft is superseded by main. Only this resumption note differs.
