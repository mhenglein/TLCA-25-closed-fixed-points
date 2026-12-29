# Two smaller contacts are not yet a smaller common reduct

29 December 2026 · [Proof](twin.md) · [Review](../../reviews/moves28/twin.md) · [Replay](twin-replay.md)

## The unproved strengthening

The theorem `Sync z x y` would give a single smaller common reduct of the old x and y whenever x differs from the opposite front c and y differs from the opposite front b. [The proof](twin.md) discharges this hypothesis if either x or y differs from the printed anchor z. What if x and y are both convertible to z?

A first attempt followed two stages until one trace advanced and the other did not. If the two original values were visible, a mismatched front would be impossible. A mixed visible/pending pair also has incompatible shapes. The difficulty is a pair of pending operators. The two bodies then share a reduct of expressions of the form

```text
stage k (front k) (item (k+1) N · free).
```

The continuation name is the same. The N values need not be the same raw payload. The outer tails are compared separately. In particular one old payload could encounter a print of z in a successor while the other reaches a different reduct of z via an outer tail. The original two-list look is consistent with both outcomes. It bounds individual contacts. Church–Rosser applied again to the two descendants of z gives no corresponding bound on their eventual join. See the [stage attempts](../../results/moves28/twin/Lockstep-archive.json) and [C021](../../research/claims/C021.md).

The proposed repair in Guardweaker assumes the two smaller contacts give literally the same endpoint. Its conclusion is correct under that assumption. This does not supply the missing assumption. Earlier proposed counterexamples wrongly changed the initial index when applying pairPrint. Guard7 records an intermediate proof state and a dependent elimination failure, so this test itself leaves the strong statement UNKNOWN.

[The next test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8169974102) targets an actual peak with two inexpensive contacts and an expensive join, including the list comparison. This distinguishes failure of a sufficient proof criterion from failure of the original injection.

## Other invalid shortcuts

* A term with a free head after the actual W is supplied need not have contained a surviving copy of W at a specified address. EraseBoth gives a basic erasure control. The proof uses two **projected** live terms and transports the markings through every reduction.
* The map to a projected syntax tree is a relation used in the proof. A literal lambda λq.f q on Ω a l would return f (Ω a l). No such computation is required. The initial reviewer objection to that reading and the correction are both in the [archive](../../results/moves28/twin/BothHeads-archive.json).
* Variables under binders may become live after substitution. The test in `Clash.both` quantifies over future substitutions. A current failure to exhibit a call cannot replace this test.
* The z produced by [the previous construction](veil.md) meets the anchor equation. The elementary off-anchor corollary for h(P(z)) ≠ z says nothing about that case. Its infinitude comes from the earlier explicit proof.

What remains open is whether some z absorbs every value of this supplier, and if so which other fixed classes still exist. A collapse of that one family would supply no upper bound on the total count.
