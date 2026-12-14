# TLCA 25 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/4c08b6662f87b152d15bd06aec66b9fe8d1aa37a) · [Research issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Previous snapshot](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/5bfd4353be51f37a02f10f9bb62cbb2f7e46d0a0)

Main includes the verified work through `692f15741b0dd370040d6ca172394da65f69edc1` and supersedes the earlier draft for those results. This snapshot uses research revision `692f15741b0dd370040d6ca172394da65f69edc1`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

A131 proves a conditional tree bound. Trace an argument repeatedly consumed and returned by a divergent head. Test whether the position survives arbitrary reductions and rule out false descent through erasure. Audit the new ReturnedArguments files against the merged inventory including A127. The count remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `formal/FrontierResearch/ReturnedArguments/Cycle.lean`
- `formal/FrontierResearch/ReturnedArguments/Last.lean`
- `formal/FrontierResearch/ReturnedArguments/Read.lean`
- `formal/FrontierResearch/ReturnedArguments/Slots.lean`
