# Checks on the action away from cycles

19 December 2026 · [Proof](../notes/history-link.md) · [Issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7861575916)

## Proof review

* The first proposal released a first named child at each vertex and used different normal forms for leaves on a merger alarm. An independent check found the finite induction valid on an acyclic graph of distinct names. The simple alarm would get stuck on two legitimate names of the same point. The version in §4 uses a wait for confirmation and leaves all unconditional links running. The induction takes place on the final quotient even if infinitely many equality links are printed after the last action link. The number of **active nonperiodic source classes** then stays finite.
* A second reading checked §2 on a noninjective source. The equal-time quotient makes cancellation valid. An arbitrary B is allowed since the instructions on the target side only apply B forwards. The use of precompleteness here is on Λ. No precompleteness assumption on M enters §§1–5.
* Independent review of the final §§1–5 and the replay found no gap. The statement now specifies a total numbering, needed at batch n. In the closed version the data tags use the actual term, hence have exactly source equality before extra links. With numerical names the extra unconditional A links supply it. There is no test of a negative answer. Extra operation tables with links at a leaf could defeat the finite induction and have not been included.
* A separate reviewer checked §6 and supplied the onto objection. The extension uses a race between cancellation and membership of a component. Membership of a literal root lets us apply the prescribed conjugacy. Membership of an unused waiting root contradicts an instruction to denote an outside point. The hypothesis of a **proper c.e.** prescribed part enters both this argument and the exclusion of onto actions. In the integer-column control a self-pointer is allowed and the prohibition on meetings of distinct heights concerns a single starting column.
* The finite test admits arbitrary compatible collapses on cycles. In particular the single-root and two-root cases cannot be distinguished by the off-cycle induction. A selector realization of a finite quotient gives no upper bound on the number of other periodic points of its base B. The exact count in §5 uses the constant base. The [unrestricted question](../research/problem.md) remains open.

## Replay

Claim base `1023b9dad8ad4d345850be24524be41d13178084`. Parent `415d635f193177361647be895f30b2ec9388d222` adds the disjoint size-eleven census. [Source](../experiments/history-link/replay.py), SHA-256 `b134fba83f965f820ad36849159880f894b9c9310111322db27955d409b827af`. Python 3.12.4 and Lean 4.33.1, one thread. No randomness.

```sh
python3.12 -B experiments/history-link/replay.py
cd formal
python3.12 -B ../experiments/history-link/replay.py --stdin | LEAN_NUM_THREADS=1 lake env lean --stdin
```

```text
{"actions": 3413, "comparisons": 1195663, "cycle_mergers": 20566, "distinct": 23817, "prefixes": 23817}
'FrontierResearch.Basin.lift' depends on axioms: [propext, Quot.sound]
'FrontierResearch.Basin.Graph.pause' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierResearch.Basin.Graph.pred' does not depend on any axioms
'FrontierResearch.Basin.Graph.fibres' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Python enumerates all labelled maps on one through five vertices, all choices of active edges retaining the cycles and all partitions of the vertices. It compares the prediction in §5 against single-valuedness on retained inputs and a direct graph of data packets and image packets indexed by the proposed blocks. It checks predecessors and the kernel also at a fresh outsider. Each action is separately checked for unique periodic representatives after common-time coalescence. The 20,566 cases with mergers count accepted partitions across all prefixes. This finite calculation does not inspect λ-reduction.

The first Lean lemma uses [closed terms and β](../formal/FrontierResearch.lean), [iteration](../formal/FrontierResearch/Injective.lean) and [Rows.over](../formal/FrontierResearch/CongruenceFeedback/Rows.lean). Its J is the second-coordinate function t ↦ K(D(t)). It assumes the row law and equality of that field for periodic inputs of equal projection. It checks existence and uniqueness over a given positive return. The graph lemmas take arbitrary types of source points, target points and labels. In the application these are quotient sets. The sum consists of data packets modulo source equality and arbitrary input packets modulo β. The hypothesis `read` says label equality preserves any predicate closed under all the groups (5). This follows by taking agreement of predicate values as an equivalence in [C021](../research/claims/C021.md), assigning false to unrelated packets. The hypotheses `data`, `mixed` and `pair` follow by second projection. The periodic hypotheses use only forward closure on the source, injectivity and preservation on its periodic part, and existence of a periodic predecessor at each periodic target.

`pause` takes the natural rank bound on active edges into nonperiodic vertices. `pred` and `fibres` do not assume a rank. They give the exact preimages under privacy of the relevant children and the whole kernel under privacy of all sources. The numerical self-reference, waiting schedules, derivation of these abstract hypotheses, enumeration fairness and conjugacy argument are ordinary proofs. No full formal build was run.
