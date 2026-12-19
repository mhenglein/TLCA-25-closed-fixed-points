# Checks on repeated reductions of a stored key

19 December 2026 · [Scope and plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7859059302) · [Argument](../notes/activation-order.md) · [Replay](../experiments/activation-order/replay.py)

Base 06ea227f2f9ebbb9600f2279fc0f60477e94d850, branch codex/tlca-25-20261214. The note, this review and the replay are one commit. The fixed-point count remains **open**.

## Ordinary proof review

* An independent reader checked the two projections in §2, the cancellation of the outer substitution in §3, the last argument in the negative tests, and the saving in §4. The reader flagged the distinction between one parallel round and the **individual length** of b required in [Key projection](../notes/key-projection.md#1-reductions-to-keep). We now specify the inside-first schedule with empty projections retained. In §3 those lengths are 16 on a and two on b. Neither number bounds the syntax size. The bound on the trial index can still grow.
* In the application to the negative printer we use the version testing the second field. We use the earlier gate search and schedule as stated in [Stored keys](../notes/stored-keys.md#3-the-negative-trials) and [Key projection](../notes/key-projection.md#4-uniform-bound-on-the-projected-return). The proof of (1) uses only congruence and actual reduction. No claim that all ordinary trials can stop after a particular fixed number of squares is needed.
* A separate reader gave and checked the restricted depth argument and read back (4). We made explicit that the short arm b works only on the displayed entries for that depth argument. Formation of a new stage by applying a stored operator to an index is outside the claim. Moving an existing payload to a deeper stage is allowed.
* A possible shortcut would have counted the release price of the path actually used as the minimum directed price. The guard example checks forced steps in a **specified** occurrence. The maximal saving uses a minimizing path, or ordinary complete developments and the triangle property. These arguments stay separate.
* The proof neither changes the printer nor chooses a uniform infinite register. A comparison based on a hypothetical merger can be made only conditionally. Its existence in that case does not imply its trial was needed to cause the merger.

## Deterministic checks

From the checkout root, with Python 3.12.4 and Lean 4.33.1, run

```sh
python3.12 -B experiments/activation-order/replay.py
cd formal
export LEAN_NUM_THREADS=1
python3.12 -B ../experiments/activation-order/replay.py --stdin | lake env lean --stdin
```

Python checked four finite schedules both grouped and individually. They include a copied argument with an inner redex, erasure, an empty round, the first guard at address zero, simultaneous and staggered advances at 0 and 2, and four advances at 3 with a gap. Each run checks every prefix up to one repetition **past** saturation. It compares steps and positions in both sites to the specified schedule, and the entire old child to the predicted list. At the contraction level the [ordered labels](../experiments/labelled-cut/trace.py) are erased and compared to ordinary de Bruijn and fresh-name substitution. The [residual grid](../experiments/key-projection/trace.py) checks its two full labelled endpoints at each square. No seeds or timeouts enter the tests.

Result in order, grouped then individual for each case

```
rounds in plan, length of a, individual length of b
4 13 4     4 13 4
1 16 2     1 16 2
4 16 2     4 16 2
5 16 2     5 16 2
2847 squares, 28430 contractions including the rectangle replays
```

Here the sites and inactive first copy use passive surrounding contexts. The experiment does not run the self-referential decoder, establish the general residual induction, decide the negative tests or check separation. A failed search for an unsupplied path would be inconclusive.

## Checked implication

The stdin command uses the complete development and triangle lemmas from [Replication rate](replication-rate.md), through its exact comparison equivalence. In [Budget](../formal/FrontierResearch/Directed/Budget.lean) Compare i s t means i parallel steps from s and unrestricted reduction from t to one common term. Steps may idle. [Development](../formal/FrontierResearch/FastestPoint/Development.lean) reduces all initially present redexes. The new theorem allTargets gives Compare j (full i s) t iff Compare (i+j) s t, for all s,t and i,j. It includes failure at every finite budget. Under the exact threshold hypothesis at s, minimum gives threshold k−i in naturals at full i s. There is no extra assumption on t. Lean reported propext and Quot.sound for allTargets, with Classical.choice also for minimum. No new axiom, admitted proof, Lean file or manuscript was introduced. The check does not implement the controller.

SHA-256 inputs with repository-relative paths

```
77a998cccff78da1aab1e8486a4935aaef43710ce0c9a12c8b9bcca4fbce2cfd  experiments/activation-order/replay.py
d8b1f8af895e1dfe172b5b85ed1dadbb31a4181e51ef45751dcb8800c677f779  experiments/key-projection/trace.py
8fa2952e7da66b3ee29b0d633c84c21d8045e3b1351a9b9a5a7dbf2a375ed0b0  reviews/replication-rate.md
```
