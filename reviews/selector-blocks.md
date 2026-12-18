# Review of the selector and copying tests

18 December 2026 · [Note](../notes/selector-blocks.md) · [Claimed paths](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7856244516) · base d4db767ed30ad473c4c5cd75dde21db67505e113, main b93cc680

**Scope.** Ordinary proofs on all closed β-classes. The Lean checks below cover the four-reply calculation and a finite branching estimate. There is no kernel verification here of the self-reference, joining, marking, lifting or selector arguments.

## Adversarial checks

* One independent reviewer checked the four replies. First force X₂, then X₁, then t. Neither u nor w needs to have its intended final value at this step. Conversely the Z calculation starts with its two projections in the replies for u,w. Only after both calculations do the **codes** feeding Y coincide. The reviewer supplied the three-projection counterexample in §1 against the single-pin shortcut. It leaves the all-pin, fully symmetric question open.
* A second independent reader checked the whole note with particular attention to §§2–5, including the two substitutions with unmatched positions in (5). A persistent origin need not retain a unique descendant. If every descendant could be eliminated individually after separate naming, confluence would eliminate them jointly and lose that origin. Conversely descendants of an original shared position can never acquire different opposite origins. This repairs the too-literal reading of [one surviving mark](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7856559856). The open equations and the hitting estimate only use the original positions.
* At the common endpoint of §5, a zero in an unmarked literal may have internal steps. No such step can make that zero supply a binder. Dropping those steps transports a putative erasure back to the common split. The disjoint-event argument bounds some presentation in a given family. It need not bound each different program in the family. The conclusion for a separately written F uses the iteration theorem.
* The row test permits arbitrary h fixing s. For a cycle of length d of h ∘ R use (h ∘ R)ᵈ⁻¹ ∘ h in (3). Independent arguments in the complement of the prescribed block are outside this result. In §6 the selector needs independent complementary arguments to compare disjoint blocks, even though only the diagonal of the selector is counted.

## Replay

From the checkout root, using Python 3.12.4 and the pinned Lean 4.33.1, run

```sh
python3.12 -B experiments/selector-blocks/replay.py
export LEAN_NUM_THREADS=1
(cd formal && python3.12 -B ../experiments/selector-blocks/replay.py --stdin | lake env lean --stdin)
```

The script uses no random choices. Its SHA-256 is `cb6999af098979b45d6c62d2a3927cb52f012bf109f66addf65bb347e9522a24`. The emitted input has SHA-256 `ee9038414bf68ce4a80fe74e14cfc90a8cf950b48053f67e66f4a108bef3976f`.

**Python PASS.** Ground congruence closure on the two unfoldings, eight test equations and four replies derives p = s. Dropping any one reply loses entailment in that finite equational test. This does not prove a minimum number of waits in λβ. The script enumerated every nonempty family of nonempty supports for (arity, depth) = (1,2), (2,2), (2,3), (3,2), a total of 142 cases. It formed the actual recursive leaf sets and searched all leaf masks independently for a minimum hit. All matched the power formula. It also enumerated 822 nonempty families of disjoint set pairs on four positions satisfying the two cross-intersections, with largest family size six, and checked disjointness and sizes by enumerating all bit assignments.

**Lean stdin PASS.** `Four.conflict` assumes the trigger equations, the replies, the two unfoldings and the use of one common five-parameter term R yielding the two projections. Those parameters are the last two arguments in U and V and the first argument in T. R can be defined by the expression under Y with precisely these parameters abstracted, followed by projection to the pair of classes. The check requires no axiom. `Four.clamp` records the elementary implication when the failing test and the two required values are given. `Slots.tree_bound` assumes a lower bound on the number of slots marking every support in one layer. It counts a cost on paths when no recursive selection has zero cost everywhere. Use the list of all slots without repetition and costs 0,1 indicating the proposed hit. The latter two checks use only propext, Classical.choice and Quot.sound. No new axioms or proof holes.

**Status.** These implications do not produce an unconditional new fixed class and do not give a finite example. The [problem](../research/problem.md) is open. The repository-wide clean-checkout result and exact revision are recorded on [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149).
