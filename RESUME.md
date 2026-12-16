# Exclude finite fixed sets containing any of a family of isolated points

16 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/hidden-orbits.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/56023059aa568408c1a8974228d9203796ecd57a) with research through `f7d7c9c99e4f330b0680be94595b6b4e604e8207`.

The [range argument](notes/diagonal-ranges.md) identifies a limit on choosing an escape from syntax. For each k ≥ 2 the [periodic action argument](notes/hidden-orbits.md#4-exactly-k-points-in-one-part-with-no-way-to-keep-just-those-points) gives k particular classes. Any closed operator fixing even one of them and any other class has infinitely many fixed classes. This does not cover arbitrary pairs. Q001 is open. Both arguments are informal. Infrastructure passed and both Python traces matched the reviewed fixtures byte for byte.

## Next test

Test whether the recovery through L can be imposed on the fixed classes alone. A rotation argument on the whole domain would need to overcome the obstruction in issue #149. Check whether the resulting operator still has finite fixed count.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
