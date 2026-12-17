# Review of depth observations and list kernels

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7795341706) · [Argument](../notes/depth-observations.md) · base `cde5ac836df65fad0a48ef92d85ed5c2e5be3a62`

## What changed

[Local erasure §6](../notes/local-erasure.md#6-simultaneous-changes-to-tagged-calls) proves the unapplied A123 result with specified normal tags by a diamond, including for nonnormal inputs. [Open payloads §1](../notes/open-payloads.md#1-applied-labels) handles different receivers in β. [Delayed observations §6](../notes/delayed-observations.md) uses a particular copied thread at I. Here a collision at arbitrary inequivalent tags suffices, and we can impose just selected equations. The open cut gives the exact applied kernel including on arguments outside any promise. For the six-step print of Key feedback the fixed receiver and unapplied versions apply. We make no receiver-recovery claim there. The simpler proposed C016 consequence for the published list was already addressed by [A022](../research/approaches/A022.md).

## Adversarial checks

* Separate reviews checked the two directions of (3), including the order of choosing p, the context, the two cut depths and the second predecessor. Inner opposite marks need not be restored by conversion after changing their enclosing tag. They only have to be harmless to the test. We only use open changes with no new capture. Exact targets need a cut at **every** operator used in the theory.
* One cannot demand the very same forest shape in the cut as in a successful observation. A constant H whose output already expanded the tail of a label can still have the initial label as fixed point. No positive cut needs to admit the original empty tail. The two specializations of the cut agree on their exterior with each other. The original observation enters via a common finished refinement.
* Two independent readings checked arbitrary data in generators, preservation under the complete blocks, disappearance of the first generator and the open equalities after the second specialization. Supplying a constant function at the index for receiver recovery needs the variable head. Body occurrences of the receiver are all applied. Neither step uses extensionality.
* The two-level counterexample came from testing whether unprinted intermediate values suffice. A separate proof check of the extension to arbitrary finite colors confirmed the negative score at a mismatch, the distinction from the box even for divergence, the transport of a link to the required child level and the front replacement by one extra expansion. The nontrivial links are essential. Replacing both stages by lists printing only β-equal pairs would contradict §3 at the example in §5. No recursion on the value of a print occurs in its own syntax.
* In §5 a common bound on the decoder costs for different programs is unnecessary. The cost held fixed while the number of iterations increases is that of one open comparison for the chosen program. The last uniformity assertion applies only to actual open choices, never to a general compilation procedure on syntax.

## Reproduction

From the repository root with Python 3.12.4 and Lean 4.33.1 on one thread use

```sh
python3.12 experiments/depth-observations/trace.py | diff - results/depth-observations/check.json
cd formal
python3.12 ../experiments/depth-observations/trace.py --stdin | lake env lean --stdin
```

The [driver](../experiments/depth-observations/trace.py) checks 48 blocks by ordered histories, ordinary de Bruijn substitution and named substitution. In 24 of them an extra print expression depends on every local variable of the consumed abstraction. We check the literal endpoint, including the forwarded generators, old field, child, base tail and any thread. This took 224 contractions. The [result](../results/depth-observations/check.json) also includes a symbolic test of the selector. At two through six colors, with three choices for each alternative, the score test and all possible front and tail reversals after applying the late links gave the intended singleton on 6,012 rows and 51,255 visited states. It uses abstract links. It does not compile a self-referential printer or decide β-inequations.

`HistoryKernel.kernel` proves both directions for the list map on whole fields at a fixed receiver. These are the project's closed terms and β. `Eqv` closes specified equations under β, equivalence and arbitrary closed application contexts. The proof uses actual substitution for composition of contexts. `Links` adds the print edges by equivalence only. The hypotheses are realization of each link and existence, for each invariant weight, of score predicates stable under β and single contextual replacements and giving the specified weight on initial lists. No score at every term or every intermediate term is postulated. The proof gives the full kernel by closure and a class indicator. Axiom report was propext, Classical.choice and Quot.sound. The first stdin attempt used a tactic unavailable with the selected imports. The final proof uses Classical.byContradiction. Existence of scores by §3, the syntax arguments, the selector and the count implications are ordinary proofs.

SHA-256 of the driver is `fee91211305b6cd0b24a344bb0c6df547ca3d579f2ac6a13e536fcf5de504ec9`. Output SHA-256 is `bed9e35e91568995d120d56e69450fc2ead0e918d3537045ae34fe4fccb93eab`.

**Next test.** Determine the count when the two alternatives of §4 are themselves installed as proposed fixed points. In particular test whether an initial negative score at a nonmember persists through a tagged family of additional fixed points. [The spectrum](../research/problem.md) remains open.
