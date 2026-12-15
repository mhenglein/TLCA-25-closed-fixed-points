# Test return to two orbits through a quotient

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/quotient-representatives.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2cb89f8b7bf9d75eb4dcc7aaa5f133eeff471541) with research through `5afa8dc2f22e75a8b024c0ad8f2b13e4155b211e`.

The [inert extension](notes/inert-extensions.md) realizes finite counts with extra equations. In the proposed path theories a single decoder cannot return representatives for even two of the test orbits. This is an ordinary argument. The infrastructure checks passed and both finite traces matched, including the 19,683 application tables. These checks do not establish the general theorem. The number of closed fixed points in pure beta conversion remains open.

## Next test

Allow different return times and collisions. Check whether one nonrepeating trajectory forces a common time, and whether a larger theory can evade the obstruction.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
