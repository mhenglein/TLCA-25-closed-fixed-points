# Count common fixed tuples for commuting maps

16 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/commuting-count.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/6388a642d7046864683260da682207a9cf4ac867) with research through `0559d5826639b2747593eeaeca5b460aaf264832`.

The [retraction](notes/one-eta-class.md) and commuting-map arguments are informal. In the specified A104 grammar a commuting family on finite tuples has one or infinitely many common fixed tuples. The criterion extends to a single map if two coprime positive powers admit these expressions. It does not cover arbitrary closed operators. Infrastructure passed and both finite traces matched the reviewed source and fixture hashes. Q001 is open.

## Next test

Test how far a single represented power suffices. Can two actual inputs force the surviving variable needed by the comparison without assuming a power law?

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
