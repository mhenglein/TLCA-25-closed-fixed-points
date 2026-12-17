# Checks on independent changes in one application

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7815423565) · [Argument](../notes/background-calls.md) · on `codex/tlca25-captured-arguments-20261217` based on main b93cc680, after [b38b84c0](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b38b84c0f86a01aac40b8d61aafdf71bbbeb2fad).

## Adversarial checks

* **Bare calls.** The β-step at a seed reads the same through any remaining power after discarding one level. The tags used for disjoint cuts are normal and different. The equality at an arbitrary tag proves fixedness but does not license a cut through a redex inside that tag. Only a single positive p is needed and it can exceed both generation maxima. The [source argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/replication-rate.md#1-calls-and-two-ways-to-use-the-input) is at the linked research revision.
* **Moving several readings together.** An equality at all closed arguments cannot simply be opened. The axes here start with actual free variables. Exterior reduction in one reading leaves inert fillings in the others, even when they are partially reduced or occur inside many binders. The Lean experiment below checks the joint statement with any prior reduction.
* **Why a mark belongs to one layer.** Just having a syntactic decomposition would not suffice. A closed mark cannot contain an entire immediate child because each child still **has a free x**. A node's own test need not suffice for all B. At distinct nodes the tests need not use disjoint groups at their joint reduct.
* **Dead copies.** Confluence permits the joint loss of sites renamed as separate variables. A live occurrence in a live child remains live since erasing it would require all relevant copies erased or the child itself able to lose it. The converse uses the exterior or interior erasure. In §4 of the argument, do not erase whole subtrees while comparing the two marked readings. A dead x child may contain the live y occurrence. Restore A only at individual dead tips.
* **Nesting.** At the least p, disjoint innermost layers permit cutting. At comparable roots one must keep the common exterior delay. The special p=1 conclusion uses cancellation only at the first children. A nontrivial right stabilizer really occurs in §7. The two-probe check uses just Ω and I and an open identity, without an ω-rule.
* **Growth.** Only one coordinate changes at once. The costs use complete development commuting with filling zeros, including inside a new generation before firing any newly exposed redex. The 2ʲ groups in §3 may each have many members. For the single-site result the uniqueness of the live leaf needs a separate proof after applying the enclosing Fᵃ, even for a filled coordinate that does not look like F z on its own.
* **Limits.** Width counts common routes across all reductions and permits no peek into siblings. A proof about the number of routes separately needed on each reduct would be vacuous. The two examples test opposite obstructions. A rightmost route can coexist with noncoincident nested marks. A bounded number of possible paths at one application is compatible with an exponential requirement at powers. Neither example proves a bound on dynamic suppliers. Nothing here converts a successful double change to a periodic term. See the [word obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/fixed-changes.md#2-the-whole-fixed-set-at-the-repeated-answer).

## Reproduction

From the root run

```sh
set -e -o pipefail
python3.12 -B experiments/captured-arguments/background_check.py | diff -u results/captured-arguments/background.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.OpenLabels.Fill FrontierResearch.Probes
python3.12 -B ../experiments/captured-arguments/background_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

The [Python 3.12.5 program](../experiments/captured-arguments/background_check.py) uses no external input or randomness. It checks open substitution under binders and the Ω loop. The head evaluator uses a spine and is checked against graph reachability for the swap. Breadth-first enumeration of one-step reductions uses nameless binders and an independent all-redex traversal, including inside operands and lambdas. The 40,000-term guard aborts rather than accepting a partial graph. For the open transposition it exhausts 54 terms with 86 outgoing contractions in total. For the rightmost control at N = (λt.Ω) I it traverses through depth 8, with 14,959 terms and 50,566 contractions from earlier levels. This latter run is bounded, with the full assertion proved separately by a grammar. The [output](../results/captured-arguments/background.json) records the words, maxima and limits.

The [Lean stdin generator](../experiments/captured-arguments/background_lean.py) checks 16 statements with Lean 4.33.1. These are local checks on actual terms. `together` advances the readings of one template on a common open reduct. `trivialRight` and `byInjection` test cancellation using the two-probe library result. `repeatAxis` and `fixedAxis` test the common delay at each branch for closed terms. `originalTip` tests tracking through fillings under binders. `coverSize` uses the joint advancement and a list of infinite bitstreams. `exponential` constructs the independent open coordinates recursively from two open axes and proves the list bound after any indicated postcomposition. The delayed bound in §6 uses the corresponding argument with the common power outside. The existence of the axes, locality, liveness and the dichotomy are ordinary mathematics, not Lean conclusions.

Axiom readback gives none for `size_eq`, `untouched`, `repeatAxis`, `fixedAxis`. Only propext occurs for `renameTip`, `closedTip`, `originalTip`, `distinctRoutes`. The other statements use propext and Quot.sound, plus Classical.choice for `together`, `coverSize` and `exponential`. No formal library additions or publication. SHA-256 hashes follow.

```text
d3af21d5572ec32b12cae11b7788f70b520702c573fe8885b3ec82b9876445eb  background_check.py
9a1dda2da1e4e5f6dee9ff287903264791adea1dacf88488bdbea8152456ec29  background_lean.py
5dc8d81eb8422db4a1a0807f6bac0ab74a9c5a1096820470335e0346aa5f2816  background.json
```
