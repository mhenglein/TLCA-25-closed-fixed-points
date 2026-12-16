# Separate fixed counts in pure β from counts with extra equations

16 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/relative-contraction.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/d4a8213e1c5ca1dfb735e6562b50cad02c5915ea) with research through `679b138d0af09e513416c4265d50708ac6633a88`.

The [first argument](notes/passive-recursion.md) preserves periodic points while excluding a route through zeros. The second gives a lift of any operator with two distinct fixed classes. In every consistent, computably enumerable extension strictly above β where the lift cancels, the lift has infinitely many fixed classes. The count in β is preserved and remains unresolved. Both arguments are informal. The two conditional Lean checks passed on stdin with propext and Quot.sound. Infrastructure passed and both control traces matched the fixtures byte for byte.

## Next test

Work in pure β. When a proof of fixedness changes, can a label distinguishing two proposed fixed points survive the new proof? Test explicit projections and substitutions before assuming an operation respects the label.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
