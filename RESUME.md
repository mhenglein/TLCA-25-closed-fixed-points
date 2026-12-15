# Relate uniform loss of input access to a query graph

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/paired-inputs.md)

Main reference [0bce7ac](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/0bce7ac0a34582fe79228dca6294636984e4a061) at `0bce7ac0a34582fe79228dca6294636984e4a061`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/daca104d998bb784459f1188720abbfe558bcaf0) with research through `fc3eb5369403f1db642c66be91c0f425dd873d31`.

Assuming finitely many fixed classes, the draft equates uniform loss of input access with vanishing of a power of the query matrix. A finite Böhm tree suffices. Both trace scripts matched the recorded JSON and infrastructure passed. The general fixed-point count is unresolved.

## Next test

Test whether a long-lived stack slot can preserve both open equations even when all pushed arguments eventually return. Check the case of a loop that never evaluates its terminal input.

Use the Global Attack Board on main. Keep pre-reset work archived and new Lean and typesetting work on hold.
