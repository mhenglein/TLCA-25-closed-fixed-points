# Separate diagonal histories even for closed readers

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/stationary-readings.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/73f2bfb8543660f64753ecf01c44af3e837f9888) with research through `e9353bc7eb3d152e10e49f13ba00f3b121d797bf`.

New parameters prevent one closed reader from recovering the slow entry from the fast entry at even two positions. The earlier A127 printer remains separate. The [conversion order](notes/conversion-order.md), [periodic codes](notes/periodic-codes.md) and [exception test](notes/exception-test.md) are included. Infrastructure and all four trace fixtures passed. These are informal results. The original fixed count remains open.

## Next test

Test whether fixing two names forces a return to the diagram on infinitely many independent inputs, without assuming a restriction on the range.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
