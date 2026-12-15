# Separate closed and open diagonal tests for fixed points

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/diagonal-actions.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/05bc0c94a098908a1f5289d38bb0eb428bc9884f) with research through `6bc793889827b2550f3ae54021206072d53ac616`.

The notes cover [variable return times](notes/variable-returns.md), [finite power tests](notes/finite-powers.md) and [switching two rows](notes/switching-rows.md). The stated open diagonal equations rule out nontrivial returns. A weaker condition on squares still allows arbitrary periods. These are ordinary arguments. The computation on names does not supply a closed lambda term. Infrastructure and all four source and fixture checks passed. Q001 remains open.

## Next test

Test a reversed orbit with a shared operator. Check which inputs must become constant after applying the reverse twice and whether finite count forces a common bound.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
