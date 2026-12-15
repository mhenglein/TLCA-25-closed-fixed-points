# Compare orbit codes and recovery of fixed points

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/open-invariants.md)

Main reference [0bce7ac](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/0bce7ac0a34582fe79228dca6294636984e4a061) at `0bce7ac0a34582fe79228dca6294636984e4a061`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/69424d6bc28186806f472e26335e147331d0ce01) with research through `9aa83c01f7fb6c17a0c478b8e943639d354d0dde`.

The draft codes forward orbits meeting at possibly different times, and distinguishes fixed points. Reading syntax and recovering a point by a closed lambda term are different requirements. Two trace scripts matched the recorded JSON and infrastructure passed. The possible finite counts remain open.

## Next test

Test whether cyclic permutation of a tuple can force a finite quotient. Check the fixed points of the operator on all closed terms, including inputs outside the encoding.

Use the Global Attack Board on main. Keep pre-reset work archived and new Lean and typesetting work on hold.
