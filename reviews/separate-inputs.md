# Review of separate inputs

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7796191807) · [Note](../notes/separate-inputs.md) · base `65048486d79d4a19494e67ed03c9acea08006245`

## What was tested

The target was one operator using two independent guards to evade the [cycle obstruction](../notes/selector-feedback.md#5-what-one-selected-argument-suffices-for). The result rules out finite counts above one in the stated syntax. There is no general procedure for recognizing such a presentation of arbitrary F.

* Does separate contractivity imply joint contractivity? The finite **equation** needs only the simpler elimination of §1, also obtained independently. Leave the general congruence implication open. As a control outside λ, take the rationals with constants and two unary operations 3x and 3−2x. For distinct a,b each single family sends every unary polynomial difference into 3(a−b)ℤ or 2(a−b)ℤ respectively. Agreement modulo the corresponding subgroup is a congruence still separating a,b. But the joint generators identify 0 and 1 by the path 0,3,1. This example has no universal application. It cannot answer the stronger question about λ.
* Can we simply freeze each value below a binder? In (2) that would throw away the association with the current s. Even constant behavior at every closed argument permits an injection. Another failed test was to follow the initial argument through all shifts. The explicit state field in (2) changes the count while leaving every shift the same as in (1). Without that field, (1) does have a closed payload on the chosen solution.
* Independent checks of the positive test required separate instantiations of powers at each earlier update. The exponent p−j−1 in §3 accounts for that. Closing a guard on one arbitrary solution would not justify such substitution. Use the specific Y(t) with the [parallel erasure property](../notes/guarded-arguments.md#2-a-general-erasure-lemma). The first-field restriction drops only the other field, by an actual projection before the terminal is used.
* An unrestricted update can send the whole solution as an argument that a later row observes. This defeated the first terminating-tree criterion. The counterexample sharpened to §6 preserves the full fixed count in both directions. There is no invocation of a terminal condition in the proof of infinitude.
* The proof of §4 allows a newly bound name to become responsible for the failure of a later test. The restarts at a fresh state need only preserve nonclosure in **some** name. Independent reviews of both infinite cases required a smaller common reduct and checked pending stops. All raw indices reached in the comparisons have closed spellings. For the pure gate cycle one must minimize over arbitrary closed packets, including reducts without visible pair structure. Contracting an application with a single normal atom need not decrease ordinary node count. The §5 minimum uses compressed size exactly as in [Selector feedback §4](../notes/selector-feedback.md#stops-before-a-binder).
* In §7 every vertex of the first graph records a single position. The second graph has a subset of active positions at each row. Counting an introduced binder as active when determining dependencies at the **previous** row would incorrectly turn (1) into the infinite case. Use the new active position only when moving to the next test. An independent inspection confirmed this convention in both checks.

## Reproduction

From the repository root with Python 3.12.4 and Lean 4.33.1 on a single thread run

```sh
python3.12 experiments/separate-inputs/trace.py | diff - results/separate-inputs/check.json
cd formal
python3.12 ../experiments/separate-inputs/trace.py --stdin | lake env lean --stdin
```

The [driver](../experiments/separate-inputs/trace.py) compares an iteration of bit masks with direct forward searches for a display or a repeated ancestor. Both check the same finite specialization with two state fields, every subset of displayed positions and every ordered pair of sources for each update. The four directed graphs are given by lists of target rows in the [output](../results/separate-inputs/check.json). They include duplicate destinations and branching. Both algorithms agree on every marked position and verdict. Of 70,720 systems, 10,492 have the unique verdict. Of the infinite cases 44,096 can carry an original field forever and 16,132 require new fields. This is symbolic computation. Conversion of the actual list terms is handled by the argument of §7.

`Separate.separate` checks §1 for a list of arbitrary length with closed Jᵢ,Wᵢ and H. It takes contractivity for each Jᵢ as a hypothesis. The input is a nested Church pair with empty tail encoded by I. The proof constructs a single closed chooser uniform in the frozen value, verifies its computation and invokes the imported [one-guard lemma](../formal/FrontierResearch/CongruenceFeedback/Systems.lean). The theorem gives β-equality of any two fixed inputs. Lean reports only `propext` and `Quot.sound`, already used by the project's substitution and fixed-point infrastructure. No new axioms. The passage to powers and the remaining sections are ordinary proofs.

SHA-256 of the driver is `a6caf90ac3c68bad2b3d4ace20104c5c2db4ba0804d497b1e7f92d417d5b9e4f`. Output SHA-256 is `d383b82a10913226ec11f04c453055ebe0b95b3c9d3c38a586d48a63c257ca76`.

**Next test.** When a program consumes the leading binder of a called row, can a surviving application still give a strictly smaller comparison or a sound finite elimination? The unrestricted spectrum remains open.
