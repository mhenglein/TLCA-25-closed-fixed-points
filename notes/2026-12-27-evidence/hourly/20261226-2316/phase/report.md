# A finite graph test for a switch to a print

H26-2316 · [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8106166813) · [main 2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89) · Q001 · 26 December 2026

**Conditional exclusion for an individual trial.** On the hypotheses below a first switch forces a positive cycle in **each** of several finite graphs computed just from the two recorded paths. One successful potential certificate rules out that switch for every reading depth and any number of splits. This improves the old test by distinguishing histories with the same depth or mass. It does not rule out a trial which has all the cycles. It does not establish separation, merger, any new fixed-point count or changed admission rules.

## Question and inputs

Can an old opening be paid for by a split simply because its mass or its maximum depth increases fast enough? Compare [the earlier price](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8103750316), [ordered labels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/ordered-histories.md), [B2 test 4](../../../swarm/B2/report.md), [v2](../../../../../experiments/dec27/swarm/LB/candidate-v2.md) and [the schedule](../../../direct/schedule/report.md). Assume the controller and residual hypotheses of that particular installation, including the first-switch floor. The independent [R3 review](../../../coordinator/lineage/report.md) §4 conditionally accepts the ancestry on fixed residual tiles. Its displayed equation concerns mass. The version used here retains actual words by the ordered labelling argument, still an ordinary dependency. The [controller review](../../../coordinator/controller/report.md) accepts the output law as an ordinary proof. The independent [9/20 replay](../../../coordinator/v2record/report.md) is rejected at the real index and supplies no switch.

Use distinct labels for the N nodes of x. Let a and b assign words over those labels to nodes u of U via A₀ and B₀. A₀ ends at a term containing U. Use only its labels restricted to the specified occurrence. B₀ ends at U. We need the ordered version of the single-ancestor assertion, stronger than numerical comparisons alone. For the selected last old start at split r there are operator words W₀,…,Wⱼ on x with j < r. W₀ comes from the written left arm. Wⱼ is the actual binder at old start t in the labelled comparison. At each k from 1 to j a common word w on U satisfies

    Wₖ = w[a],     Wₖ₋₁ = w[b].

The square brackets mean substitution at every letter, leaving existing bracket structure alone. The projected copy must be traced in the same labelled rectangle. The claim that a suitable copy exists and survives is a dependency. Matching just the two masses cannot replace it. The other inputs are r+i+1 ≤ d+t, d ≤ p, N,p ≤ n, n ≥ 11 and 2^n ≤ i+1. Here p is the left round budget, d is the height difference, i is the assigned index and n the record bit length. In particular x is written and every node needs at least one bit.

## Ordered paths which must occur

A path goes to one original letter. Ignore concatenation and write A or R when descending into a bracket. A one-letter word has just the empty path. Every actual word always has an outer letter, for instance its last symbol. The depth of any path in an A₀ label is at most p. In a parallel round a selected operator already has a lambda at its root. Inner contractions are below that binder. The new brackets wrap the old binder word only. All other changes concatenate words. Each round therefore adds at most one unit to maximum nesting, even for nested selections. The same bound holds at the selection for W₀.

Follow the **left** old binder through its argument transfer to the B of B M, then to the first M. Those two transfers each add A. The i and l supplies each add R. The d supply contributes both alternatives at the returned D because its entire body is d. Either R or A can be chosen to reach the same d binder history. The j and r supplies add two R entries, then the left s occurrence adds A. Read these additions from outside to inside. They form either

    Z = ARRRRRAA,     Y = ARRARRAA.

Every previous left-binder path v thus gives both Zv and Yv in the next left binder, provided the designated old chain with these supplies survives. This only uses a path inside each word, so extra exterior prefixes are harmless. The old s s site must remain unguarded. Other guards and the two discarded terminal supplies cannot be substituted for an old start. Use the actual path, excluding the independent far terminal. Beginning with an outer letter at the first start gives **every** concatenation of t−1 blocks from {Z,Y} in Wⱼ, all ending at that letter. The choice at each occurrence is independent, even when the two occurrences carry identical content. No identity of origins across two unrelated readings is needed.

## Finite decision procedure

Choose a period z comprising Z or Y or two such blocks. Every prefix of length 8(t−1) in the infinite repetition is an available path. For each node u in U fix any outer letter D(u) of b(u). The implementation uses the last. Make vertices (c,h) for original node c and residue h modulo the length of z. For each path v in a(u) to c, add the following edges for all h where the segment of the periodic word **ending just before h** of length |v| spells exactly v.

    (c,h) → (D(u), h−|v| mod |z|)      weight |v|−8.

Include empty paths. Periodic matching may wrap. Allowing extra edges from too-short prefixes only weakens the test. This graph has at most 16N vertices. Missing isolated vertices can take potential zero.

For a proof, decompose the actual path in w[a] into a prefix s to a particular u of w, then a suffix v in a(u). The path to D(u) in w[b] is exactly s. The periodic-prefix condition is inherited. Repeating at every split gives a walk that removes those suffixes in order. This does not require the two sides to have the same last letter. It is the reason to store the letter as well as the phase.

If there is no positive directed cycle, let P(y) be the largest weight of a walk ending at y, allowing an empty walk at every vertex. Remove any repeated-vertex segment without decreasing weight. There is a simple maximizing walk and 0 ≤ P ≤ K = 16Np. Every edge x → y of weight w satisfies P(y) ≥ P(x)+w. Conversely summing such inequalities around any cycle gives nonpositive weight. These are checkable finite certificates. Telescoping along the j suffix removals gives

    8(t−1) ≤ 8j + p + K.

But p+K ≤ n+16n² < 8(2^n−n) ≤ 8(i+1−d) for n ≥ 11. The floor and j < r require t−1 ≥ j+i+1−d. Contradiction. The argument works with any specified period and bound K satisfying the displayed strict bill. For the three tested periods and indeed all one- or two-block periods the budget follows directly. Thus every such graph, even for each permitted choice of D, must contain a positive cycle for a switch to remain possible.

## Checks and limitations

[Phase.lean](../../../lean/hourly/20261226-2316/phase/Phase.md) checks the syntax-level suffix extraction for arbitrary substitutions, the charge theorem for a prefix-closed language and any valid potential, the numerical budget and the contradiction. It assumes the ordered chain, input bounds, and a valid potential. The combined theorem Phase.exclude uses only the first t−1 opening obligations. Phase.branch proves all finite choices at the same designated letter given both inclusions per step. The lambda residual semantics, opening shape, graph construction and the simple-path argument are ordinary mathematics. No Lean theorem about a controller or the spectrum is asserted. An initial unavailable induction lemma and subsequent arithmetic normalization and lint diagnostics are preserved. The final [readback](../../../../../results/dec27/hourly/20261226-2316/phase/observations.md#out-2) passed. The only reported axioms are propext and Quot.sound. Run from this directory with python3.12 ../../../TLCA-25-swarm-live/lean-slot.py < Phase.lean using Lean 4.33.1.

[demand.py](../../../../../experiments/dec27/hourly/20261226-2316/phase/demand.py) tests the two possible choices on the same initial letter. Run python3.12 -IB demand.py. All 16 requested four-block words occur among 1,258 distinct paths to that letter after the fourth opening, with maximum depth 32. The two terminal supplies here complete without opening the next old P. [Output](../../../../../results/dec27/hourly/20261226-2316/phase/observations.md#out-6).

[pending.py](../../../../../experiments/dec27/hourly/20261226-2316/phase/pending.py) runs a separate control where the terminal supplies overlap the next old opening. Perturb the original left binder with a marked A, R or ARR nesting. All 16 four-block demands survive with those suffixes. The longest observed paths are 33, 33 and 35. These are artificial initial labels for measuring propagation, not possible initial words of an actual trial. Run python3.12 -IB pending.py. [Output](../../../../../results/dec27/hourly/20261226-2316/phase/observations.md#out-10).

[phase.py](../../../../../experiments/dec27/hourly/20261226-2316/phase/phase.py) runs deterministic controls with python3.12 -IB phase.py using the repository's labelled interpreter. It checks every potential inequality or extracts and checks an actual positive cycle. [Output](../../../../../results/dec27/hourly/20261226-2316/phase/observations.md#out-5). The first slow run was stopped during the fourth example. The revision caches the raw term per round and detects an explicit predecessor cycle early. There is no inference from the interrupted run. The closed relay controls instantiate B2 test 5 with the normal finite field filler used by payments.py. They exercise the labelled paths without installing the full controller or claiming an approved minimum. They already fail an independent free-path test of minimization.

| Relay layers | Rounds | Max mass | Max nesting | Z | Y | ZY |
| --- | ---: | ---: | ---: | --- | --- | --- |
| 1 | 8 | 39 | 5 | K=0 | K=0 | K=0 |
| 2 | 12 | 209 | 8 | K=0 | K=0 | K=0 |
| 3 | 16 | 1059 | 11 | K=0 | K=1 | K=1 |
| 4 | 20 | 5309 | 14 | K=3 | cycle +8 in 3 edges | cycle +8 in 5 edges |

A cycle is inconclusive. The 20-round control needs a real comparison of the periods. The all-Z potential still succeeds, even though a single edge can carry ten matching symbols. A synthetic doubled Z has a positive Z cycle and a Y certificate. Repeating one letter 21 times is harmless for either phase. Pure depth therefore discards relevant information.

**Remaining question.** Can a *minimizing* pair have positive cycles for every period, with all the edges compatible with one actual ancestral word sequence? Test simultaneous demands from the two copies of the d binder. Unrelated positive cycles do not supply them. Stop here before another numerical variant. No changes to the repository. No build, clean reproduction or integration. The claim is local pending independent review.

## Independent review and Lean follow-up

The independent reader found the phase direction and the conditional core sound. The main formal gap they identified was passing from the finite graph inequalities to the local path inequalities. I addressed that step after review. The [combined input](../../../lean/hourly/20261226-2316/phase/Join.md) concatenates Phase.lean, bridge.lean and layer.lean. Run python3.12 ../../../TLCA-25-swarm-live/lean-slot.py < Join.lean. [Final check](../../../../../results/dec27/hourly/20261226-2316/phase/observations.md#out-1) passed. The first layer attempt used a reserved tactic word as a case name. The diagnostic is retained, and the final constructor is named transfer.

- Phase.graphToWord proves the graph-to-path implication. Use P(c, |s| mod m) on a path s. For sv a prefix of the period, v matches from residue |s| mod m. The edge starts at the end of v, with exactly the residue required by the local bound. The graph on paths does not need a globally fixed last letter.
- Phase.Hist allows arbitrarily many concatenated transfers at one round, provided each new bracket encloses a preceding-round word. Phase.outer and Phase.depth supply an unguarded letter and the depth bound for this syntax. Phase.Supply lists the required particular bracket inclusions, including both transfers at d. Phase.inherited proves both paths from these inclusions.
- Phase.graphExcludes combines these checks assuming a bounded valid graph potential, a valid period prefix, an initial selected history, actual ordered links, an outer letter choice for the second substitution, the listed transfers and the numerical floors and limits. It accepts a limited prefix of old transfers of length t−1. The combined source has SHA-256 e7e044c1d0fc0f11400b235b1e1551a7405256d313b8b5867cff767c3418e601. Only propext and Quot.sound are reported for graphExcludes. The added bridge has not received a second independent review.
- Constructing a potential from absence of positive cycles remains an ordinary proof. There is no Lean proof here converting a lambda trial into those hypotheses or showing that a minimizing trial must have a successful potential. The [other replay](../../../../../reviews/dec27/hourly/20261226-2316/depth-audit.md) measured outer siblings. It cannot certify the interior paths. See the [scoped handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8106535022).
