# Constrain an entire argument stack under finite fixed count

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/long-arguments.md)

Main reference [0bce7ac](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/0bce7ac0a34582fe79228dca6294636984e4a061) at `0bce7ac0a34582fe79228dca6294636984e4a061`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/05d69ddfc70391f062f9e6fecffc8e75f5baa108) with research through `fd4d49c4b5f63afa5af8cdc935a684ae219be115`.

The sketch gives a simultaneous stack test. Under its stated hypotheses, sufficiently long completed pushes force the observer to be constant after finitely many iterations. For the identity observer this forces one fixed class. The three JSON traces matched, including 10,171 stack entries, and infrastructure passed.

## Next test

Can one recover different fields simultaneously as the powers are removed one by one? The unrestricted count is open.

Use the Global Attack Board on main. Keep pre-reset work archived and new Lean and typesetting work on hold.
