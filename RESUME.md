# Count both copies in proofs of self-application

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/double-trace.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/1b2ddbb637413a9c9d67ff4372cfac47a45f412c) with research through `9d6f86b9cb476f6dbcd4cd2a62b42d76062234d5`.

The draft studies predecessor selection and uses signed weights on visits in a proof of X X = X to exclude equality with the identity in some cases. Some proofs require every copy for the nonnegative test. The test is per proof and does not give a total classifier. Both trace fixtures and infrastructure passed. The general arguments are informal.

## Next test

Test a change in composition order against the number of choices realized by fixed-point combinators. Keep these choices distinct from all fixed classes. The original cardinality question remains open.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
