# Compare periodic lifts with their projections

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/positive-rate.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/bf915d00ac0ff7970e52d34c276a5d3c7011947b) with research through `5d9ac5871a93db4e6b184d73aee62ba57fb6afc9`.

The draft preserves fixed-point rates under the reduction to injections. It gives disjoint cycles above nonfixed periodic points without increasing the fixed set. The corrected argument uses fixed-length blocks. Three trace controls and infrastructure passed, including 96 schedules. The block induction alone does not verify the general theorem.

## Next test

Check whether finite count permits every fixed class to have positive asymptotic cost. Distinguish proper periods from new fixed points. The original cardinality question remains open.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
