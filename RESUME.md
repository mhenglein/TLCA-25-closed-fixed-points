# Reduce finite trees and test incompatible readings of fixed points

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/return-phases.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/947e97f01a7941f807d42656ff74a1cae545dbbe) with research through `ebcd584c31574258135aac65d281ffab755334c8`.

Given a fixed point with a finite Berarducci tree, the [draft reduction](notes/permanent-cuts.md) gives either infinitely many fixed classes or an equivalent finite system with root-active bodies. The second note constructs an injective operator with a single exceptional pair of labels and infinitely many fixed classes. Both trace fixtures and infrastructure passed. These informal arguments do not settle the general count.

## Next test

Test whether an exhaustive finite list of fixed classes rules out incompatible readings across all normal codes, even for a repeating state. Preserve the distinction between label collisions and an exhaustive count.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
