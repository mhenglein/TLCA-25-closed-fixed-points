# Checking the exception at Curry’s answer

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7748755329) · [Proof](../notes/exception-test.md)

**Status.** Ordinary arguments. The question was whether a finite proof can identify one omitted answer of a list program. [A139](../notes/fixed-traces.md) already gives infinitude if any pointwise choice is unlisted. The new injection misses the whole list. Passing through the specific answer to rule out **its** recognition takes a hypothesis on one end. The free-variable result and the last example distinguish two promises for the very same closed program.

**Checks on the proof.** Three read-only reviews covered the two main arguments.

* Restoring z from a closed specialization can replace an entire application by a neutral cut. The needed invariant compares *local fillings* by conversion, including the stored arguments. A final common reduct within cuts allows the filled path to be replayed literally from the iterated J layers.
* The control projection uses four activations, since a cut can hide even the second use of the argument in the second half until the fourth. Factor with a fresh mark in place of the whole wrapper and then restore it. This keeps the position chosen by the actual reduction. The second reviewer found no other gap in §1.
* For arbitrary pointwise choices the third review checked the two extra positions, the alarm and loss of a free variable at an application. The label x q proposed at first was replaced by ⟨x,q⟩. An input needing a name can discard it when applied. Simultaneous avoidance of further c.e. classes requires the same answer to be outside them before the construction. The waiting program is chosen after that set is given.

**Exact finite checks.** Run `python3.12 -B experiments/exception-test/trace.py`. The [program](../experiments/exception-test/trace.py) uses [the literal four-identity list calculation](../experiments/guarded-arguments/trace.py) and replays each of the 96 contractions under [both named and de Bruijn substitution](../experiments/regular-separation/probe.py). The [fixture](../results/exception-test/trace.json) has SHA-256 `72060a0f02a5d9bdb62dc46539447664f4dfab1b7516a272c511ee65f3726617`.

Insert z independently as operator at any of the four a positions of the two halves. All 16 terms reach the pending pair when z = I. With z free, eight stop after one layer, six after two and one after three. Only the original reaches four. The test checks the exact three-layer expression, both expansions at the first list pair, three recursive returns with the second position and one erasing application. This models selected cuts and actual head steps. The universal position proof, constant-on-closed classifier, c.e. diagonal and unbounded behavior were not inferred from the experiment.

**Lean probe.** Can [the actual A139 descent](../formal/FrontierResearch/FixedTraces/Descent.lean) compare **two** changed operators? Single worker Lean 4.33.1 through stdin checked `FrontierResearch.FixedTraces.Exception.two` with propext, Classical.choice and Quot.sound. The compiled Result module was absent. The check read the eleven existing FixedTraces sources through Family in dependency order on stdin, using the existing compiled imports for other dependencies. No library or generated proof files were added.

The hypotheses were agreement of each closed template with C on closed inputs, the local `Split` for the two templates, the omission of the proposed common X from the list, and the choice law for Y at every closed operator. Assuming the two Y values equal X, transfer fixedness from the first to C, use uniqueness of the preimage to obtain both `Back` hypotheses, and apply `Descent.separate` at the productive `call Y` on both sides. The result was False. The new local split including the waiting construction and the four-layer proof are **not** formalized.

**Next test.** The argument breaks at an end that can meet the main payload. In particular it has not excluded two listed answers collectively admitting an exhaustive classifier.
