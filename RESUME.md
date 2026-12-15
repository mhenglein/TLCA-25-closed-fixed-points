# Bound iteration depth at a fixed comparison cost

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/replication-rate.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/87dbabadd0ca34b492840b53cc17e07fc928e341) with research through `5756107284ef9ad92ffe43c069247d4ef4ab13bb`.

Assuming a finite number of closed fixed classes greater than one, the draft derives unbounded directed parallel cost at every fixed point as iteration depth grows. It also rules out nontrivial forward reductions returning to that point. These are ordinary arguments. The two trace fixtures and infrastructure passed, including 42 parallel pairs.

## Next test

Test whether a finite exhaustive family forces comparisons at arbitrarily large depths with a uniform bound on the starting side. Mere agreement of the observations does not give that bound. The original cardinality question remains open.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
