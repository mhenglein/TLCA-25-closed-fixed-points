# Checking the history obstruction

20 December 2026 · [Argument](../notes/growing-arguments.md) · base 74a2f837.
The five files in this change are the replay unit. Use the revision
linked on [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149).

## Adversarial tests

* In (λa.a a)x the source has one site and two histories. The target
  has two sites and two histories. This refutes a levelwise bijection.
  The ladder uses both triangles and allows a delay.
* Duplicating x y gives correlated siblings. The product uses one
  outer slot and one position in its filling. It does not combine
  an x in the left copy with a y in the right. The five-step supply
  counterexample concerns a different map. No incoming supplier is
  reconstructed from an endpoint.
* A reviewer questioned applying Rᵢ to a nonfixed row. Such an
  application is unjustified. In (2) first remove Rᵢ at each leaf,
  then evaluate the rows. The test called leaves allows arbitrary
  row results. A single fixed surjection suffices by recursive
  preimage choice, with no compatibility assumption across periods.
* A finite family of disjoint groups each giving one open axis does
  not provide the mixed return. The generic solutions use distinct
  free names. Their closed tag instances can all coincide. Likewise
  in [the two-name test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7884440385)
  the auxiliary solution need only solve its own operator. Freeze
  using closed exhaustion alone to classify these outputs.
* The isolated batches pass the numerical lower bound. A second
  slow component defeats the simple uncountability test. The
  countable-cover obstruction excludes the combination.

## Replay

From the worker root with Python 3.12.5 and Lean 4.33.1 run

```sh
python3.12 -B experiments/captured-arguments/growing_check.py | diff - results/captured-arguments/growing.json
cd formal
lake build FrontierResearch.JoinCost.Expose FrontierResearch.Recurrence FrontierResearch.Relevant
python3.12 -B ../experiments/captured-arguments/growing_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

No random seed. The [Python test](../experiments/captured-arguments/growing_check.py)
checks all old-redex subsets on terms of sizes 2 through 8 with
a free z and a redex, plus three hostile terms. Four adjacent
triangles per trial give 8,752 comparisons, tracking 9,321 free
positions. A separate tree implementation checks small developments
against the shared representation before the eight fast turns.
[Data](../results/captured-arguments/growing.json) report literal
occurrences. Liveness here uses the nonerasing proof.

The [Lean experiment](../experiments/captured-arguments/growing_lean.py)
has 18 axiom reports using at most propext, Quot.sound and
Classical.choice. The first draft left impossible application versus
abstraction cases open. Explicit constructor disjointness closes them.
The ladder uses terms with free variables named by their addresses.
Ray uses occupied sites, with the live interpretation proved in §2.
Row.join checks the parent equation under the no-abstraction-at-each-level
condition. Row.onto assumes a history in each field. The address
lemmas assume an onto pair map and the stated evaluation laws.
Burst.five and Burst.slowTurn test the actual terms. Topology,
the passage from a mixed return to (1), and the list and injection
proofs remain ordinary arguments. No general fixed-count theorem
is certified.

SHA-256

```text
001f62b9315c99d74fed487f878cba4d87a21a0c6ecfc56583eaba2a5948ce30  experiments/captured-arguments/growing_check.py
17668af58baae82293a4fe8238058fd234b312b9ca35e5f5b937b9984fb17067  experiments/captured-arguments/growing_lean.py
32ce5a32fc21a1c751c4f2839bf065085c7d5462db4cadbc6d91a89b8f1e1e18  results/captured-arguments/growing.json
```
