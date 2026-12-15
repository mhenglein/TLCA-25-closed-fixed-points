# Review of the graph and the two times

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7724844196) · [Proof](../notes/pointed-decision.md) · local base `545f574ad8af52d32c7f6c15cd28de69c2904520`

## Ordinary review

* An independent reading of the graph checked the direction of the two tests. In the finite case the trace of V up to the first binder gains exactly k pending arguments before that pop. In the infinite case all k frames persist. Both one-vertex examples were checked. The discarded-copy example came from the falsification pass. The family test is justified using the marked set as a closed set for the graph, avoiding an extra inference about specializing an open head.
* A separate reading checked the simultaneous binding to the same closure in an arbitrary productive input at D. The two copies share every earlier alias. No equality to a closed fixed point is required of the productive specialization. The open argument from [A108](../notes/closed-choices.md#2-why-the-tests-can-be-repeated) supplies the implication from two closed period tests. The setup and slow-identity costs in the new examples were read back including the final lookup. The salt argument uses preservation of the operand up to β at a surviving completed push, including the case of a nonnormal salt.
* At fixed D the parameter cannot be reached at a variable head as the Ω spine would then need two different arities. After descent to an operand this uses equality **at each closed substitution** to an idempotent zero. In contrast the varying-operator family passes through the pair with constant operator and solution I. A classifier required to work on zeros alone would not be covered by that comparison.

A path between values is an obstruction to separating them by a classifier. The absence of a path does not give a computable classifier. Neither result closes the gap from a particular family of choices to an arbitrary fixed class of a hypothetical finite set.

## Computation

Run `python3.12 -B experiments/pointed-decision/trace.py` with Python 3.12.4. No randomness. The [recorded output](../results/pointed-decision/trace.json) and source were independently read back.

* For the two reductions ending in the same ambiguous graph, every substitution was checked with de Bruijn indices and fresh names by the [existing probe](../experiments/regular-separation/probe.py). The ancestry tracker checks that all final application positions have sources. Iteratively removing vertices with no remaining successors tests for a reachable cycle. The checker specializes to k = 1 and the same reduction on both right copies.
* The checks include the earlier discard, the simple binder example, and 60 zero certificates and 60 open equations over m = 2,…,13 and five tags.
* The closure machine records 527,243 visits, measuring both times for 39 asymmetric pairs and 28 controls. The row m = 0 denotes the separate control (λv.D (v v))(λv.D (v v)). The cutoffs are 3,000 visits for the initial trace and 150,000 after a descent. Hitting the cap before the required pushes is UNKNOWN. The trace picks frames still pending at the cutoff after four extra pushes. Only the ordinary proof establishes their permanence.

No formal or exhaustive computational check is claimed.
