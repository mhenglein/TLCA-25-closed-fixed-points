# Review of growing inputs

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7794500987) · [Proof](../notes/growing-inputs.md) · base `af57875687cfd78ad362412898feda7ca69adc34`

**Outcome.** The direct-only printer in [Key feedback](../notes/key-feedback.md) has infinitely many fixed classes even if every eligible direct negative is attempted. This closes its proposed coverage test negatively. An eligible cycle cannot return on an arbitrary representative of these classes either. The argument uses directed comparisons of actual terms and requires no enumeration of fixed points. The unrestricted printer has a different trial program. For that program these same formulas always give S, leaving its separation problem open. No new count is established for [the spectrum](../research/problem.md).

## Points checked

* Exact factorization matters twice. At an application the weak-head prefix retains the last argument. At an abstraction the suffix starts with the installed pair, without altering the actual common endpoint. Moving to an unrestricted later join in the size induction would be invalid.
* Independent readings checked cancellation at unfinished fields. A mark has the exterior free wrapper name and a closed payload. With disjoint marks a cofinal completion keeps some copy of each at different slots. In §3 use the six-step reading from the closed side even if the trial allows local names. One may also run the recurrence contradiction for any sequence of uniformly bounded spelling sizes.
* The first-key bound of Xₖ is zero against G[X₀] because **all** shifts are forward reductions. It is on the unpriced side. The forward path from a trial to the selected input is on the opposite side and cannot be reversed at zero cost. The unrestricted upper bound only needs existence of certificates, as in Key feedback §1. The contradiction at P uses the actual exposed literal P and initial J, with thread B.
* Two independent checks gave the g-round delayed construction. A further reading checked the proof with reductions in the tags, and the passage from finite overhead to mean price. The operator stays fixed as g varies. A modified operator still needs a new separation argument.
* Review of §6 identified a needed choice of continuation. We now use the triangle construction with a separate free wrapper name. This fixes the old slot on the left. The optimizing trial can be fixed forever at an attained minimum of the detrended integer prices. No such minimum is assumed in the other case.
* A size-only proposal for positive prices would have to exclude arbitrary high parallel expansion by the charged spelling. Even adding an argument erased by a constant lets it expand irrelevant data at an arbitrarily high rate. The actual target in §6 is the specified shifted key.

## Reproduction

Python 3.12.4 and Lean 4.33.1 with one Lean thread. From the repository root use

```sh
python3.12 experiments/growing-inputs/trace.py | diff - results/growing-inputs/check.json
cd formal
python3.12 ../experiments/growing-inputs/trace.py --stdin | lake env lean --stdin
```

The [driver](../experiments/growing-inputs/trace.py) uses the small guarded programs from [History actions](../experiments/history-actions/trace.py) with actual five- and six-argument stages and a closed G[Ω] thread. For the literal identities the program bodies are arbitrary. It checks 80 splits, with g from 1 through 4, shifts 0 through 3, and tags I, K, Ω, Ω I and I Ω. All 360 single contractions agree under de Bruijn and named substitution. Separately it enumerates all one-round successors of the argument up to the first required frame counts, checking 5,776 states counted across the frontiers. For these tags the one-round outcomes include all reducts of the tag. The [result](../results/growing-inputs/check.json) concerns finite inputs only. The program does not simulate self-reference or search for β-inequality.

**Lean question.** Does the directed comparison with idling give the recurrence contradiction and the claimed mean cost with an arbitrary initial change of spelling? The stdin driver reads the prefix through `roundsBound` of [Bounds](../formal/FrontierResearch/PeriodicOpen/Bounds.lean) and imports [Budget](../formal/FrontierResearch/Directed/Budget.lean). No file in the formal library was changed.

* `Growing.excludes` assumes growth for all reducts, bounded spelling sizes, a step preserving Compare and an initial comparison. It applies the node bound to the priced arm at an index exceeding that bound.
* `Growing.rate` assumes the lower price of shifts, the structural descent at all prices, both initial comparisons and the possibly varying return budgets. It bounds the sum at a literal recurrence using the parallel rectangle via Compare.right.
* `Growing.amortize` removes the fixed overhead when the bound holds on all multiples of a cycle.

All three compiled with propext and Quot.sound only. The forest arguments, the premises just listed and the unrestricted upper bound remain ordinary mathematics.

Driver SHA-256 `5bc6644543ec108166f84c7b3b6b449667702d4a3458052389f37ffddc55f6eb`. Output SHA-256 `9dfd2ed030d309958540ce9a05edd6730bb6d99c8af1aa76bc96075e8014c7a0`.

**Resume.** Test forced selection on a *fixed* proof of a merger when the available return cost grows with depth. An estimate that only lasts until the accumulated price reaches the initial key cost does not suffice.
