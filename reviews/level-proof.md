# Review of one instruction per level

17 December 2026 · [Proofs and limitations](../notes/level-proof.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7824034584) · codex/tlca-25-20261214 from 795397abbf27483875277de12f7909f5096e4500. Exact revision and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Adversarial checks

* The first test was whether a fixed script could only reach finitely many levels by projecting its own contractions. Independent work found the same obstruction with a register of open calls. The proof in §5 is for actual β-paths. The labels of their exposed levels do not certify any passage from an old token to a printed one.
* An independent minimum argument used simultaneous comparisons of the parameter with K and the trial end with P. Retaining both budgets works when both comparisons are read at the last print. The proof in §2 only needs the class of the parameter, by projection. It keeps just the operand prices. At an application there is no need to assume the level opens. At a binder the old-to-old step must shrink the **endpoint**, since factoring out head steps alone need not save a charged round.
* In applying [Fixed endpoint §3](../notes/fixed-endpoint.md#3-charging-a-match-between-different-colours), old packets are literal binders, all printed ends being matched against old packets only. At a changed opponent, the raw charge is on the sum after both normalizations. Earlier key comparisons do not need the smaller budgets of a later pair. Distinct levels have disjoint normal first fields. A single address at zero is necessary for the given alignment proof.
* A separate review checked that one must keep the original fixedness proof when permitting a cheap word, make every literal default return cheaply and guard nonnormal c during the compulsory delay. We use the Curry spelling and supply c as normal code. The literal experiment first failed with an unguarded recursive head d. After guarding d, the decoder p I could still run once p was supplied. Guarding **both** at w makes the prefix compulsory. Using the code as the open variable in the full program is justified by the test on all zeros, without assuming it is always normal.
* [Moving phase §3](../notes/moving-phase.md#3-protecting-all-the-cycles-by-a-rate-test) also separates using low prices and still has many other cycles. The new estimates apply to a nested operator with an exceptional parameter, sums to a common endpoint, arbitrary **changes** of parameter within one comparison, and entire finite neighbourhoods of trial spellings. The cheap restriction uses its own installed list. Its lower bound cannot be combined with coverage of the full list.

A final independent read of §§3–5 confirmed the compulsory prefix, five-round decoding allowance, arbitrary parameter changes and unrestricted infinite count for the restricted test. It also pointed out the all-length price bound on each surviving probe. The default in the full schedule instead has an upper limit at most one.

## Checks

```sh
python3.12 experiments/level-proof/trace.py | diff - results/level-proof/check.json
cd formal
python3.12 ../experiments/level-proof/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Experiment and stdin](../experiments/level-proof/trace.py) d51e864da534c270aa3041cfaa9e3783cb38b878186d15b3795be21316813561
* [Interning and substitution](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Output](../results/level-proof/check.json) 24b5091be9cd7298a60347b6de74101d336ac06f35d47939690ec9558c063f74

Python 3.12.4 PASS. The script compares the exact terms obtained by both orders of the projection square through n = 16. It enumerates every possible next parallel reduct at each step of 34 forced prefixes with h from 2 to 18 and two tags. It removes the three sets of guards separately and checks the actual resulting binder and code decoding on c = I I. Their grouping in parallel is an ordinary argument. The list has constant stub prints and Church list indices. The recursive levels use spine numerals. No scheduled approvals or asymptotic claims were tested by sampling. No randomness.

Lean 4.33.1 stdin PASS with one thread. Does a one-layer exit bound on joint joins impose (6) at the minimizing spelling under arbitrary changes of parameter? Level.mixed proves this for y = v assuming the exit rule and a least price. The first attempted Grid import lacked a cached object. The check includes its [two rectangle lemmas](../formal/FrontierResearch/JoinCost/Grid.lean#L11) over the existing Budget import. Only propext and Quot.sound were reported. The literal program, its exit rule, the neighbourhood extension and the counts are ordinary proofs. No formal build or global audit.
