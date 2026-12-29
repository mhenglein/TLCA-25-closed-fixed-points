# Review of label separation and endpoint size

29 December 2026 · [Argument](../../notes/moves28/arc.md) · [Lean fragment](../../notes/moves28/Gap2.md) · [Replay](../../notes/moves28/arc-replay.md)

## Result

PASS within the stated scope. A reviewer outside the construction and fan work read the [Arc8 quantifiers](../../results/moves28/arc/ArcReview-archive.json) and then the [Gap2 addition](../../results/moves28/arc/GapRead-archive.json). The reviewer also checked the attempted transfer to [literal V terms](../../results/moves28/arc/LiveFan-archive.json). These are separate reviews by the same reviewer. The integrator checked proofs, syntax and replay independently of the original fan author. No adjudication of Q001 follows.

## Checks and boundaries

1. **Quantifiers.** For fixed g,s the existential choice between I and Ω precedes the universal quantifier over h. It precedes the two term arguments as well. Both directions of the injection lie under the selector hypothesis on h. No one closed supplier is asserted to work independently of h and the parameter. No computation of the choice is claimed.
2. **Directions.** The asymmetric comparison allows the left program to be arbitrary. The right stream is generated from a selector. The proof uses the last packet before head exposure and the last list afterwards. The smaller bound is on a common reduct, which is essential when the proof is used to transfer a lower bound. No claim that an arbitrary subterm of a representative is itself a reduct of a chosen equivalent representative is valid.
3. **Costs.** In the fan, the two explicit starting reductions are an outer contraction and a reduction of its argument. Only the body and argument of the right-hand redex and its contractum are rigid. The whole right-hand redex can fire. Its two possible reducts, including itself, are fully accounted for. The first is impossible on the other side. This clarifies the shorthand in the raw review. Nothing relies on normalizing arbitrary terms.
4. **Transfer.** Both arms in Skew reach the same syntactic endpoint. The factor used before wrapping is increased by the cost of the fixed selector and the overhead of the endpoint. Zero is a permitted but weak factor. The refutation uses one. The hit predicate is at a single z. All three representatives satisfy the corresponding anchor equation individually.
5. **Scope.** The unrestricted Sync assertion is false. Its specialization to a common pair of W34 program constructors remains unresolved. The proof gives no example of finitely many fixed classes above one. The positive and negative statements can hold together at the very same parameter.

The [separate flag audit](../../results/moves28/arc/OneLink-archive.json) correctly identifies what the old two-list test alone cannot conclude. Its verdict is limited to that line of proof. The outer waiting lambda retains more information than the test exposes. See [the next investigation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8170487827).
