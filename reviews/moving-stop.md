# Review of What a stopped printer can identify

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7829767851) · [Note](../notes/moving-stop.md) · base `c96808be1085dd0556df81d029c97b856ac1ab28`

## Independent checks

* One reviewer checked the application stops, the open argument at the earlier stop, preservation under selector completion, propagation through an empty field and the extension to residual binders with at most one use. The same reviewer supplied the width argument after testing the stronger inference that arbitrary sources admit literal presentations. That inference is missing. The bound in §3 requires the **selected** intermediate payloads to stay in the specified class if the finiteness assumption is made only there.
* A second reviewer challenged the cut before the packet and the literal spellings in the minimum. In particular a comparison to one arbitrary predecessor is insufficient. Section 6 uses their counterexample. The later check covered the flat prefix, the weak head run on a fresh driver name and the right selector bound. A projection in a large tuple need not avoid the test. We pay even for every right round.
* A third reviewer checked the bounded-width argument and identified two problems with preliminary word tests. Erasures can offer a letter if unused binders are requested, so one cannot exclude all the §2 steps that way. In a second version a record of all previously supplied arguments in the operator made normalization fail with a repeated divergent entry. Resetting the record after **each** letter works. The present argument uses the complete pairs returning I, including that solution, and the presentation example uses the duplicating operator λx.x x.
* The first reviewer separately checked passage from hypothetical substitutions to one actual path. At a cut the second part can lose a prefix of inserted rounds, since crossing the cut projects it further. That prefix must be allowed when maintaining the invariant. The reviewer supplied the counterexample to the extra lower bound on sums. For transfer, at each original round restore a finished field before the next one. The extra steps carry the old payload once, so inner insertions lift. Arbitrary join completions in place of designated residual squares are not justified here.

The proof does not force any one spelling to carry words of all lengths. A reading can need insertions and a different reading can need different insertions. Neither result ensures separation at a stop or filters out all third classes.

## Replay

From this checkout, Python 3.12.4 and Lean 4.33.1 at `819816b2` were used. No random choices. The small reductions use [de Bruijn syntax checked against fresh names](../experiments/fixed-descent/control.py) through the [existing helper](../experiments/regular-separation/probe.py). The first version of the control treated the initial tuple application as one operand after flattening its spine. The test failed and now explicitly puts this getter back together.

```sh
python3.12 -B experiments/moving-stop/trace.py | diff -u results/moving-stop/trace.json -
cd formal
python3.12 -B ../experiments/moving-stop/trace.py --stdin | lake env lean --stdin
```

[Trace](../experiments/moving-stop/trace.py) · [Output](../results/moving-stop/trace.json)

* Five rigid tags through the first field. Periods 1, 2, 3 with the actual six/four generators printing I. Every phase reproduces the exact successor field. Cases include an ignored Ω and a divergent operand copied twice. The repeated tuple projections are replayed once per distinct slot and the result used by congruence. These are finite examples of the openings. There is no finite search for inequivalence.
* The peak in §4 was replayed on both orders. The 51,456 cuts use an independent finite check on plain schedules with all subsets of the alphabet as possible offers, lengths 8, 6, 4 and word sizes 1, 2, 3 respectively. In 6,464 cuts an avoiding suffix still adds one completed word. This checks the simpler counting control only.
* Lean stdin verifies `FrontierResearch.ScheduledProbe.rectangle` on the repository term type. A schedule gives a predicate per parallel round on closed pairs. Each selected redex must satisfy it for **all** β representatives of the two parts under the **same** closing substitution. This is the allowance obtained by forbidding chosen letters, by taking the predicate false on those pairs. Across any reduction a parallel path with the given schedule projects to a path with the same allowances, and the initial path endpoint reduces to the new endpoint. The proof checks renaming, substitution including under binders, the local square and the full rectangle. Axioms reported are `propext` and `Quot.sound`. This verifies the weaker individual specialization rule. The simultaneous stack argument, field reading and counting theorems are ordinary proofs.

SHA-256 digests for this replay

```
6ac1c1fcd1c3ef95b13338c5106619c2c91166781f08e89dd316a28a00e12f14  experiments/moving-stop/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
d4c99677703c5087526efc93593eb422df53f8cbb951eaac92bc067ad522bf28  results/moving-stop/trace.json
```
