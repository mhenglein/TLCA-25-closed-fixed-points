# Bound erasure depth for a finite tree with closed divergent leaves

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/erasing-observations.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/ce4d337eb642fb88378dce670d8ac1ddb3acfdc5) with research through `54c66c90d42f7495723a9b00dbe5cdf70d1ed288`.

Given one fixed point with a finite displayed tree and closed divergent leaves, the draft gives either a closed injection of all closed beta classes into the fixed classes or a uniform bound on finite erasure depths. The hypothesis is needed in the argument. The [rate transfer](notes/rate-transfer.md) and [orbit tests](notes/orbit-returns.md) are included. All three trace fixtures and infrastructure passed. One unavailable pre-reset link now points to its construction in issue 146. These are informal results. The original count remains open.

## Next test

Test which terminal trace constraints survive duplication and whether they bound erasure depth without the tree hypothesis. Distinguish runs that never reach a terminal visit.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
