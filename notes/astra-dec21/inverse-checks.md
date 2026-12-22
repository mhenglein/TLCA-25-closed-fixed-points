# Testing a closed inverse in the one-class example

22 December 2026 · [Question and proof](inverse.md) · [Cyclic phases and a separate cost calculation](phases.md) · [Exact operator](certified.md)

## Result and dependencies

The one-class operator has an onto shift on common-time classes and no closed inverse there, even on the clean inputs. In particular the existence of predecessors, including a computable choice depending on the input spelling, does not supply a closed term making the choice. This resolves the inverse question in the earlier note. It leaves the possible fixed counts open.

The proof of §§2–5 in [inverse](inverse.md) was independently rederived under four ordinary inputs. These are the kernel as link connectivity, the projected comparison with per-join charges, the self-referential clean wait and the total finite certificate dispatch. The review checked that these inputs apply to the given installation. It did not formalize them. The final-edge argument in §4 is spelled out to avoid an unjustified cancellation at U.

In [phases](phases.md), the first-hit lower bound and the distinctness for the self row use the same inputs. The two-row example gives F P = Q and F Q = P. It does **not** give P ≠ Q. The comparison at the first return to U in §4 and its paid variant require separate review. Only the derived arithmetic there is covered by the corresponding Lean check. No conclusion in the inverse proof depends on these cost estimates.

## External Lean

[The complete input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/152#issuecomment-7933065471) concatenates the gap, walk and cost tests. SHA-256 `5881e229cc886074883c5412f598029c1dc2491a4eb9756f3e45a96a16f65f55`, including final newline. From `formal/` at [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c), Lean 4.33.1:

```sh
lake env lean -DwarningAsError=true -j1 --stdin < "$scratch/inverse.lean"
```

The independent replay passed with the same eight axiom reports, each using a subset of propext, Quot.sound and Classical.choice. The first test checks a gap in (N,2N+2], the barrier implication along a backwards path, exhaustion and the sink inclusion. In the exit bound, the next row must satisfy F B_j = U. Dropping this fibre hypothesis would give a false unrestricted assertion about the next first hit. The walk test assumes the reading of a projected join in `peel`. Its distance e is d+1 after peeling. The last test assumes distinct suppliers of the intervening times and, separately, the price hypotheses for the paid variant. It derives b_i ≥ i+2 and the numerical lower bound 5,768 in the indicated two-row paid case. The preliminary arithmetic test had two unclosed goals. Both were closed by `omega` and the fibre hypothesis was made explicit.

## Finite controls

All three deterministic scripts run in Python 3.12.5 with assertions enabled and no randomness.

```sh
cd experiments/astra-dec21/inverse
python3.12 -B graphs.py
python3.12 -B CheckPhases.py
python3.12 -B forced.py
```

* [Graphs](../../experiments/astra-dec21/inverse/graphs.py) chooses row inputs among U and the W inputs for one through four rows. It identifies fixed cycles with U and tries both alternatives on longer cycles. Kernel agreement, the deletion of U, gap and barrier tests are direct graph checks. [Phases](../../experiments/astra-dec21/inverse/CheckPhases.py) extends this script with rational potentials. The totals are 700 schedules, 914 models, 7,926 gap checks, 6,932 barrier tests, 214 models with early hits, two with nonidentity exit permutations and 217 moving cycles.
* [Independent congruence test](../../experiments/astra-dec21/inverse/forced.py) closes the chain equations, congruence under F, F U = U and fixed-class collapse on finite prefixes. There were 107,820 assignments for two to four rows and 26,505 with collapse. None forced a violation of the tested bounds. The two planted false early hits were both flagged. In the two-row test the equation system forces neither an early hit nor a contradiction on imposing the hit at 3. This is a finite test of the stated laws alone. No computation here decides a β-inequality.

## Stopping point

A blanket terminal separation is false. Cancelling by simply throwing away all terminal edges at U loses exits. The inverse proof counts them instead. Direct addition of charges across distinct projected comparisons and repeated charging of a certificate on later comparisons are suspended. Only the actual proof offered to the printer is priced. The next test is whether the same two-row computation can meet U under the actual reduction rules, and if it cannot, whether all other period-two classes can be exhausted.
