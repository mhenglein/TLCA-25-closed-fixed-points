# Reduce a proposed finite count to separating named fixed points

16 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/partial-columns.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/7eb9131026041a32124723d3ccbbe8513a58e482) with research through `8e33d754bddf0ded3b0c467cd1f5343d46a88f32`.

The [argument and review](reviews/partial-columns.md) give a criterion for realizing n fixed classes with an operator that separates n named points under the specified links and a computable bound on proofs. The construction of the bound assumes a finite example. The converse still requires actual separation. In particular the criterion gives no new finite count. Q001 is open. Both focused Lean stdin checks passed for the abstract kernel and one selector obstruction. Both Python traces matched the fixtures, including 10,368 finite graph and ordering cases. The full equivalence is informal.

## Next test

Can a finite proof distinguish one chosen fixed class from all other fixed classes? Test a late identification with the protected point under the deadlines in section 8. The proof must work for arbitrary certificates.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
