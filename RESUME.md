# Separate finite histories from predecessors of unbounded depth

16 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/driven-returns.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b0ebc27a353ee5ca952d113b89a3d03ebe9cc40a) with research through `cdd58a2b36acf84c95261f67108b6c886ccdf0c8`.

The [exit test](notes/exit-programs.md) uses two commutations. The later note gives an operator and a term reached from every finite depth with no immediate predecessor that itself admits all depths. The operator has infinitely many fixed classes. Both arguments are informal. Infrastructure passed and both Python traces matched their fixtures, including 3,171 contractions over nine histories. Q001 remains open.

## Next test

For a written input X, test whether a computable range can force the required hit at X under the finite fixed set hypothesis. Check the dependence on the spelling of X and distinguish it from a test on its β-class.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
