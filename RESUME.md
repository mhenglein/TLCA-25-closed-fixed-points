# Test one head contraction per layer at free and closed operators

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/open-speed.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/519ad6d62945ab97518442398e1ee7a07ced0263) with research through `d697980cf65e00477a937b935aec89b6138e8c0a`.

Under the one-step bound the draft singles out Curry at a free variable and gives a guard description at closed operators with no abstraction reduct. The ordinary proof is under review. The trace fixture matched for 72 closed traces and 617 surviving open events. Infrastructure passed. A head step differs from a parallel round.

Through `68a71fb0f2a33b03ecdc937aa7d787fb36953102` the [one zero value argument](notes/one-zero-anchor.md) proposes that all outputs of a closed operator agree on the stated tests if it takes one value with no abstraction reduct and has finitely many fixed classes. The [review](reviews/one-zero-anchor.md) records a corrected cost calculation. The trace fixture matched across 64 guard pairs, 244 tagged unfoldings and 1,024 schedules. Infrastructure passed. These controls do not establish the general proof.

## Next test

Can two inequivalent fixed points agreeing on all these tests force an inseparable pair for classifiers defined only on fixed inputs? Agreement alone does not imply finiteness. The unrestricted cardinality question remains open.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
