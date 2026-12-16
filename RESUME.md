# Test two applied labels and transfer erasure through forward unfoldings

16 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/erasure-transfer.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/9981339da526e14b057722d5cde40f5e0bfc600c) with research through `cbcd86e7f787fc48a68d3916fbb6e63386136c7c`.

[Changing one call](notes/hidden-changes.md) can produce any prescribed finite number of answers above one in a family with infinitely many fixed classes. [Two observations](notes/open-payloads.md#3-two-observations-after-one-power) suffice for an injection under the stated list conditions. A single injection with one periodic class allows arbitrarily long finite delays before an observer becomes constant. The latest argument bounds erasure for actual forward unfoldings, with no uniform conclusion from periodicity alone. These arguments are informal. Infrastructure passed and three Python traces matched the fixtures byte for byte. Q001 is open.

## Next test

Does finite exhaustion force a representative with arbitrarily long matching application prefixes as in section 2? Test agreement of erasures separately from equality of fixed classes.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
