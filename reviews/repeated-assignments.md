# Review of the name assignments

18 December 2026 · [Argument](../notes/repeated-assignments.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7855892915) · Based on `08a413ebb25f4ee9ecbaade6d512791a2e337860`

**Status.** Ordinary proofs. Assignments with a separate address for each request force one periodic class. There is a sparse implementation of the basic equations with all n anchors distinct and ℵ₀ further cycles of each positive period. The sparse implementation omits the priority rule. The rule has an upper bound conditional on implementation, and adding its links literally invalidates the tree argument for separation. The general priority question and TLCA 25 are open.

## Adversarial review

* One independent reader checked §§1–3 and the argument about the trees. It is essential to preserve the spelling dependence of p. Only the stipulated A and C spellings use (3). The two spare and C tests are distinct. In the deletion proof the finite list of remaining components may be chosen nonuniformly. We need only codes of representatives and do not decide the equivalence of names. The needed paths respecting D must survive the deletion.
* A second independent reader checked §§4–7, including the disjointness at height zero **before** the orientation, the redirection of positive cycles, the induction for omitted assignments, literal dispatch at the join, and the two pending arguments in the state construction. The four-edge cycle test in §7 retains (4) to justify the use of aliases. The test alone gives no merger.
* A third independent reader checked the projection and repeated links. For π₁ it is the **entire** K u that must be compared, including possible reductions of that term. Separate addresses at the same ends are parallel edges. A tree proof on a graph with repetitions discarded would be insufficient.
* Rechecked [ordered links §2](../notes/ordered-links.md), [tree presentation §§1–2](../notes/tree-presentation.md), [the decoder](../notes/anchor-rows.md#literal-endpoints), the covering and priority arguments in [partial columns §§1,7–8](../notes/partial-columns.md) and [A006](../research/approaches/A006.md). At an anchor we require a strict subterm of the given join of the inlined labels. Just knowing that both decoded terms convert to the desired payloads does not justify descent. The raw last tags distinguish all pending cases and the reserved branch releases the literal payload. The proof of (7) uses arbitrary closed parameters, including those with no weak head normal form.

## Checks

The question for Lean was whether a directed multigraph with at most one outgoing edge per vertex and no adjacent reversal on a walk forces the claimed forms of walks between sinks, between a sink and an immediate predecessor, and between distinct immediate predecessors of sinks. Arbitrary incoming edges are allowed.

```sh
python3.12 -B experiments/repeated-assignments/replay.py
export LEAN_NUM_THREADS=1
cd formal
python3.12 -B ../experiments/repeated-assignments/replay.py --stdin | lake env lean --stdin
```

* Python 3.12.4 passed. Two small guarded branches at raw Church zero and its unnormalized successor took 5 and 6 steps. Two applications of K and three state calls at H = I also passed, checking substitutions with [the named and de Bruijn implementations](../experiments/fixed-descent/control.py). These are finite examples of dispatch and state calls. They do not implement the universal printer.
* The graph replay tested 2,197 instruction tables for three active columns with offsets zero and one, two reserved columns, two anchors and undefined instructions. There were 638 redirections. An independent bounded closure at heights zero through five checked the required translations at heights zero and one. Three choices of default targets per table gave 6,591 graphs. Undirected edge counting checked the tree assertion on components containing sinks. These finite checks make no decisions about equality of arbitrary λ-terms.
* Lean 4.33.1 checked `Assigned.sinkEnd`, `Assigned.oneEnd` and `Assigned.twoEnds` with no axioms. This assumes the orientation and walk hypotheses. It does not verify the λ-term comparison, effective construction or class count. No formal module was added.

**Next question.** Can a priority implementation collapse the surplus states without generating the comparisons that identify the anchors? A solution would have to establish both the upper bound on all closed inputs and the separation for the very same syntax.
