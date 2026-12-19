# Checking the range obstruction

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7857908991) · [Cross-references](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7858068704) · [Proof](../notes/return-obstruction.md) · [Replay](../experiments/return-obstruction/replay.py)

Base 0ffc2d7b9ec76d6e43945da32149e0255cb1422c. Ordinary proofs. Two independent reviews of §§1–6 found no substantive gap. Both requested clarification of the use of the Ω test in the mixed-grid consequence. The argument in §5 now specifies it. No change to the problem statement or existing conditional formal results.

## Audit

* In the first proof the operation with a two-sided identity is chosen **after** the pin. The original [A062 argument](../notes/open-labels.md#7-consequences-and-controls) applies at n = 1. For all other counts use the separate §§2–5 proof. It needs only singleton fibers at the clean tuples, which follows directly from each exact kernel. In particular at n = 0 use any off-diagonal pair of different clean zeros to see variation, without a second symmetric class.
* Section 2 uses confluence to reach a clean stage, not a syntactic assumption on every reduct of the supplied input. An internal reduction cannot expose a binder from a zero. In (4) all unmarked constants in H, including any input texts appearing there, are retained on both readings. A proper subterm must be closed when testing it as a zero.
* In §3 a mark completely covering a filling is a **buried** mark. This case cannot be dropped. Marking the two histories separately permits variables to have arbitrarily many occurrences after joining the lifted open paths. Each occurrence gets a fresh argument in E. A filled coordinate is closed even under ambient binders. The diagram can be searched for by enumerating just the finite equalities, including free Y. The reduction argument guarantees such a certificate only in the case of permanent waiting.
* The two searches are nested mathematically. If (6) holds at its own texts then p = d and the closed M suffices at that value. Otherwise p is clean and (3) applies to the actual tuple. The second search tests **positive** alternatives, including a possible abstraction in rᵢ. On success (3) uses the fixed outer p and the same written programs as in (7). The proof does not assume the changed inner waits are still zeros. It uses their β-values in the certified equations.
* Q₁ need never fix B and Q₂ need never fix A. A different R may be used to put t in D. The numerical bound of three is by contraposition of condition 2, not a total of all inputs used across the proof. If each list of length at most three passed, use the input w and two packed raw names of the requested data to get condition 2. Both (7) equations concerning P(p) are needed.
* In the finite-fiber case the two selected histories may have been chosen from more than two candidates, which is why each fixes **both** A and B. On a shared site the decoders must agree in index by distinctness of the p entries. The common filling value can differ from pℓ. The H example shows that this extension requires control on the other representatives.
* For §6 the comparisons use arbitrary Q,L, possibly different for every w and exponent. Injectivity identifies the preimage **after** a reply. Raising to the larger exponent is on the output side and preserves the fixed classes being tested. Deleting one exceptional index suffices if only one index records hits. The statement applies to a hypothetical finite-count example after an injective change of operator. It does not transfer an arbitrary Q,L back through that change.

## Reproduction

From the checkout root, Python 3.12.4 and 3.13.13 agree. Deterministic standard library only.

```sh
python3.12 -B experiments/return-obstruction/replay.py
```

```text
67 contractions, each checked by named substitution too
57204 site checks on tuples up to length four
62 admissible success tables for four waits and three anchors
```

The replay includes four concrete loops, a proper buried mark in a projection before its input is changed to a pair, both readings of every site case with free variables and two rigid reduct sets for the H example. It checks all displayed successful contractions with de Bruijn and fresh named substitution. A failure to reach the written target in 120 selected steps would be inconclusive. The remaining finite loops check the table of values on tuples and the final choice of an exceptional row or column. These controls cannot detect a general failure of β-equality by bounded search.

SHA-256

```text
18fddff6d4c27e22e1e77ef4d75270863b0c2c0bc1f614f84059e4c589accefd  experiments/return-obstruction/replay.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
```

From formal, with the pinned Lean 4.33.1 and LEAN_NUM_THREADS=1, use

```sh
python3.12 -B ../experiments/return-obstruction/replay.py --stdin | lake env lean --stdin
```

All four printed axiom sets are empty. In namespace RangeObstruction the theorem two verifies the two site readings with possibly different decoder indices and a shared value at the pin. mapEq transports them to lists. arms uses the lists, two classified families of unary programs and the two specified endpoint readings to give an explicit formula for M. padding assumes injectivity, a fixed point, the two response equations, a hit and a reply. It checks preservation of the fixed output, cancellation and equality at the increased exponent. The checks are on arbitrary types. The constructions of clean waits, lifted reductions, numerical searches and the final results on closed terms remain ordinary proofs. No new Lean file or full build.
