# Checks on active recursive arguments

19 December 2026 · [Argument](../notes/active-implementations.md) · [Issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7861330126)

## Readback

* An independent check of the iterations confirmed the factor kr, the direction B ∘ G = G^(rs+1), and two needed hypotheses. To evaluate a choice on names at the second probe, mere agreement on closed arguments would not let us replace the whole operator. For the tower the later construction must give a choice even at the arbitrary predecessors tested in the earlier step. No assumption says that all of these predecessors have finite fixed count.
* A second reading of the full proof checked that the uniform choices are quantified before varying R and that a first certificate needs only one compatible reply per index. At different indices use different probes. At the same index a single permutation suffices for equal times. At different times require disjoint B cycles for the component conclusion. Representatives of all forbidden classes and finitely many orbit bits are existential choices. This does not compute them from B. The same reader observed the strengthening to early iterates in §2 by applying Bⁿ after enough update steps.
* Two independent readings checked that a pending block reads as a **variable**, also when it is returned unapplied. A literal A layer in the target may be unmarked. An activated block may grow several layers, all reading as one application. No claim counts the number of physical layers by the number of marked calls. A reduct inside the arbitrary final operand of Ω is unrestricted. A direct class count using (4) gives infinitely many fixed classes independently of any omissions.
* The probes in [Hidden changes §3](../notes/hidden-changes.md#3-varying-one-active-call) change a matched binder and application with a fixed arity record. The k labels in that example need not come from one assignment satisfying (1) and (3). The [finite table control](../notes/closed-signals.md#1-exact-boundary-with-additional-equations) permits extra equations. The finite-range argument by itself does not recover pure β from that extension. At B = Ω all the updates still unfold, but finiteness already fails. Neither the tables nor the divergent base give a counterexample to the implications used here.
* The two-path objection in §6 came from a separate falsification attempt. It applies when the only requirements on the short path are its source and endpoint. A time-sensitive version would have to show why the reply cannot already have been used and how subsequent projections preserve the needed restrictions. This question is left open.

## Replay

Base `aef9070129d32bf5c719db2574e84b67eb08b4a0`. [Python replay and Lean input](../experiments/active-implementations/replay.py), SHA-256 `1db46d124b9c322211e0bc78725c22a6fda9343265331e684bef965062d260bd`. Python 3.12.4 and Lean 4.33.1, one thread. No randomness.

```sh
python3.12 -B experiments/active-implementations/replay.py
cd formal
python3.12 -B ../experiments/active-implementations/replay.py --stdin | LEAN_NUM_THREADS=1 lake env lean --stdin
```

```text
{"failed_test_pairs": 20, "grammar_edges": 6144, "grammar_words": 1008, "periods": 1650, "probe_bodies": 160, "two_stages": 2544, "updates": 320}
'FrontierResearch.UpdateTest.back' depends on axioms: [propext, Quot.sound]
'FrontierResearch.UpdateTest.collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierResearch.UpdateTest.two' does not depend on any axioms
```

The script replays every selected β step with de Bruijn indices and [independently named substitution](../experiments/fixed-descent/control.py). It uses arities one through five, the four base terms I,K,Ω,Ω K, all words through length six over A,C on eight tails, one through four repetition pairs in the failed test, and all maps on three points with exponents one through four in the algebraic checks. The word comparison counts edges with multiplicity, including self-steps. These are finite controls.

Lean uses [Closed, Beta, Fixed and Infinite](../formal/FrontierResearch.lean#L268) with no normalization or solvability assumptions. [Iteration](../formal/FrontierResearch/Injective.lean#L37) has exponent zero evaluated at the argument. The input defines a closed power operator and proves its evaluation. The inclusion `back` uses a positive product and (1) at the common operator. The calculation `collapse` assumes closed L,T,V giving (1) and exact periodicity on every closed input and uses [constantFamily](../formal/FrontierResearch/DeedBox/Missed.lean#L271) under the negation of a sequence of inequivalent fixed terms. The two-stage calculation uses just the two displayed laws. These checks do not formalize arbitrary computable assignments, eventuality, the waiting argument, marked readback, or the original dichotomy. [Q001](../research/problem.md) is open.
