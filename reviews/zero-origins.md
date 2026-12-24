# Review of disjoint calls with prescribed histories

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7826194197) · [Proof](../notes/zero-origins.md) · [Two different prices](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7826689035) · [Lean result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7826830104) · branch `codex/tlca25-captured-arguments-20261217`, in the commit containing this review after [a26f9cf2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a26f9cf2515ea066f28aa16299448bad7e6c6958/notes/slow-arguments.md), main base b93cc680.

## Result and limits

The disjoint selection does not require a state word, fresh binder or bound on how often the input can split. It uses a positive slot at the outside, with an outer power and a choice of refinement. The inside of that slot contains a whole layer for F, with a tree of expensive inputs all starting at one chosen labelled driver. The chosen exponent and choice of refinement need not work at other positions. A separate descent gives a pair of positives from a **single** collision. The results assume the open need and weak head conditions. They do not give the missing upper bound on fresh starting terms. [TLCA 25](../research/problem.md) stays open.

## Attempts to falsify the proof

* **Arbitrary labels.** An independent objection pointed out that a raw argument might be used by the operator, and pigeonhole need give only a large fibre. The driver supplies the label as a separate operand, with a literal restart before decoding. This is different from calling F on the label. The finite range argument in §2 uses the entire closed domain of the raw λ-map. Applying pigeonhole to the image of the syntactic translation alone would not work.
* **A zero hidden in a label.** The raw Ω input immediately defeats absence of a proper closed zero. The syntactic translation is needed for the pending geometry, not for the fixed equation. In its intermediate grammar an unfinished let can itself contract and duplicate or discard pieces. The Lean check includes this case in both readback and safety. There is no use of normalization of arbitrary inputs.
* **Unfinished binder.** A parallel round at the last h may reduce the label underneath h before feeding I. The release lemma produces a possibly changed label with an actual one-round path. Its restart is available at the original source with zero **price**, even though an actual reduction was required. Pending ages and class of label are different invariants.
* **Nested agreement.** Minimizing the size of a **common reduct** would not justify taking the larger child at the next step. The inner child might be the only available descendant of one of the two sources. The object minimized in §3 has two neutral positions that may be strictly nested, each with its own actual path. Their outer spelling need not be reached from both. Disagreement uses a forward separation that would itself give the excluded disjoint pair.
* **Separating at the cost of destroying earlier spellings.** An independent objection concerned preserving only filter membership under separation. In §4 only the original disjoint sites have their steps withheld. Track through the entire trial, including separation, before selecting which copies to restore. The other copies, even a copy giving the new site, catch up before the path is accepted. In the other case reserve and earlier positives are disjoint, so joining anew inside the reserve leaves the positives unchanged. A statement about keeping an arbitrary pre-existing family in this case would need more proof.
* **Getting every child from a one-child certificate.** This was the main review risk. There is no such inference. The localized price gets one new positive and is discarded. Inside that position the first join provides a cone with no pending calls. The second minimum starts independently with one labelled driver, has the **all-child** rule, and uses the first join only for its target. The proof reads all the child histories on the driver arm. The Lean experiment checks the order of the quantifiers and the all-child step at arbitrary depths on syntax. Neither the held path nor a join identifies the two arms' earlier events. No backwards alignment, including in the five-step projection example, is used.
* **Wrong side of the comparison.** An arbitrary late reduct of the new Y may lose the bound. The earlier source Z, in contrast, may advance without limit. This is exactly the direction of the rectangle in (3). Holding reuses the original earlier choices and their certificates.
* **Equating a filter with an open class.** A one-hole term can have several live descendants later. Mere filter membership does not license the ordinary one-live equation. The last proof in §5 separately uses the unique live occurrence of powers and ordinary neutral and positive laws. In general even a neutral gap need not be the identity.

## Reproduction

From the repository root use

```sh
set -e -o pipefail
python3.12 -B experiments/captured-arguments/origins_check.py | diff -u results/captured-arguments/origins.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.JoinCost.Expose FrontierResearch.OpenLabels.Fill FrontierResearch.Directed.Delay
python3.12 -B ../experiments/captured-arguments/origins_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

[Lean 4.33.1](../experiments/captured-arguments/origins_lean.py), reusing [the layer and budget calculation](../experiments/captured-arguments/sites_lean.py) on stdin. The 19 new dependency reports use at most propext, Classical.choice and Quot.sound.

* `Tagged.faithful`, `noHiddenZero` and `robust` check both directions on arbitrary closed terms and the abstraction result for a closed piece at an arbitrary reduct. `Reads.step` works on a parallel round, not only a chosen strategy.
* `Origins.go`, `fixed`, `release`, `allTicks`, `clash` and `protectedStage` test the actual labelled syntax. The fixed equation assumes Q I →* F. The clock uses a normal Q. The mismatch proof recovers equality of label classes even for different k,Q. Recovery of the delay itself from pending syntax is ordinary.
* `Origins.protectedOrigin` starts with a fixed zero X, an equal spelling R, open need at F z and a weak head step at every reduct of F z. It gives an S reached from R, **then** accepts any k, normal Q and labelled driver in X's class. `Tree` has finite recursion on remaining budget. Every layer uses a relation with a separate filling allowed at each free input, and no rule to omit a free input. The relation requires an actual path from that same driver and the depth cost at every node. `earlier` checks the subsequent comparison. The experiment does not prove the filter, finite range, collision descent or chronological selection arguments. See also [the prior replay experiment](slow-arguments.md#reproduction).

[Python 3.12.5](../experiments/captured-arguments/origins_check.py) · [recorded trace](../results/captured-arguments/origins.json). No random sampling. Reuses the syntax of [Background](../experiments/captured-arguments/background_check.py), [Sites](../experiments/captured-arguments/sites_check.py) and [Carried](../experiments/captured-arguments/carried_check.py).

* 715 input cases, comprising all closed terms through eight nodes and eight specified labels with repeats allowed. Test 394 single-step simulations, all 1,130 parallel targets at the starting encodings, and 1,620 terms through depth five, cap 10,000 per input. Check one-step decoding also on edges leaving those terms. The binder probes use a 100-step limit.
* For k=0,1,3,9 check 232 pending inputs with 1,334 parallel targets. Check 520 fillings of four fully explored open examples, cap 2,000 per graph, including a copy and an erasure. Compare direct parallel reduction to separate open steps and per-site steps on all 26,000 resulting targets counted with multiplicity across sources.
* At k=0,2,7 advance one to five releases, copy under a binder, hold the original in one copy and use the advanced spelling under the other. The 15 cases verify 975 ordinary steps across the trial, held and catch-up paths. These are replay controls, with no assertion of a collision at those operators.

SHA-256 hashes follow.

```text
1586679aee1f29f8cb5a3a13f77ca9dd831590b51b708d8816df2b72e950f57a  origins_check.py
2411a2010597acf6c7e39e823b85bda8f5ac75e9bc61fcfc0534e1409538fc73  origins_lean.py
8a6dcd80c425e17eeaacd5b746d26140049b501320761a7ca15fdf8e27952ff5  origins.json
```
