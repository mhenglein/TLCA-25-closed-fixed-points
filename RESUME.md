# Test all tails on the fixed set and change the representation

16 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/tail-substitution.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/f4ce896242276b16b25a885be5581aa90e7b2898) with research through `e7ee80de5f1a18d8c8a7d5cb225671dccda26309`.

An infinite computation can preserve every fixed point at every tail in pure β. The example has infinitely many fixed classes. Rotations of length at least two separate the outputs in this example. The extension to an injection requires the stated path condition. These are ordinary arguments with [review notes](reviews/tail-substitution.md). The infrastructure check passed and the trace matched the fixture, including 39 equation checks and 822 rotation stops. The finite-count question Q001 is open.

## Next test

Test whether a finite exhaustive list forces a common surviving occurrence in the comparison of the two projections. An unrestricted path condition and the undecidability premise are both unproved.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
