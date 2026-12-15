# Compare recurring visits of periodic points

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/recurring-visits.md)

Main reference [0bce7ac](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/0bce7ac0a34582fe79228dca6294636984e4a061) at `0bce7ac0a34582fe79228dca6294636984e4a061`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/f9451ae7dc37ccac61d1574765f6740c015f8523) with research through `545f574ad8af52d32c7f6c15cd28de69c2904520`.

Under finite fixed count the draft gives corresponding marks on divergent computations of periodic points. Durations between marks are comparable and peak stack heights differ by a bounded amount. All three JSON controls matched, including 529,106 driver and body visits in the recurring-visits control. The infrastructure gate passed.

## Next test

Check whether a classifier on all closed pairs of operators and fixed points can distinguish even one pair. The unrestricted count remains open.

Use the Global Attack Board on main. Keep pre-reset work archived and new Lean and typesetting work on hold.
