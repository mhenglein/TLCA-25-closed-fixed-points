# Review of the slow-target test

18 December 2026 · [Proof](../notes/slow-targets.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7828007422) · base `04c4c361cc0d7f3a10e03d08541a7c737218629e`

The question was whether a guard could protect a target against arbitrary closed fixedness proofs, including long ones. The result excludes a finite count for schedules whose inputs all pass the comparison test, and proves that this improves the earlier parallel test. It does not establish the test for the unrestricted negative schedule.

## Adversarial review

* One independent check of the prefix projection supplied the two-slot counterexample. Recording a fresh symbol at a step does not attribute the argument mark to the surviving copy. The valid positive direction only needs that each projected identity generates both symbols and that the next binder retains them. The last I D counts too, saving one step in (3).
* A separate review of §§1–4 checked the H+4 stop, the full phase versus a proper phase in the head spine, the fourth binder and head of D versus g, the first possible blockage from the s operand in the original right half, and both price inequalities. The completion in §2 now explicitly advances all remaining copies to the same phase before replay of the open join. There is no convergence requirement on the tag.
* An independent review of §§5–6 checked the earlier joins used to choose the increasing sequence, the possibility r=0 in the old cost test and the use of the **installed** program for the constant C. A separate labelled trace identified distinct contributions to the second binder. I added these copy numbers to the saved check and retained the special brackets through comparison of all the endpoint labels. No mathematical objection remained after review.

These are ordinary arguments. They use residual projection with ordered histories, the installed list reading and linking calculations, internal normalization by boxes, early cuts, and the two-traversal SKI root argument cited in the note. In particular no proof of the completeness of an approval procedure was imported from a setting assuming two distinct answers.

## Checks

With Python 3.12.4 from the repository root, no external packages, randomness or search over unknown terms,

```sh
python3.12 -B experiments/slow-targets/trace.py | diff -u results/slow-targets/check.json -
shasum -a 256 experiments/slow-targets/trace.py results/slow-targets/check.json
```

* [Source](../experiments/slow-targets/trace.py) SHA-256 `53705699f588c8471abf8ed8ffadaff16ec7aeb3f0976d695adadbd12a99ce35`.
* [Output](../results/slow-targets/check.json) SHA-256 `0947af0ccc00de7c53f740355e288613b74f1f636ad31ccf7bfcfae68e593a64`.

The driver checks start at all 52 phases of the four tested delays, with a divergent last operand. They compare head reduction and a Krivine machine from the base on the small field used there. The 850 decoration cases for H=4 include the initial identities, both halves, their supply sites and their application spines. Seven run past generation five. That finite cap alone gives no unbounded claim. The history simulation numbers nodes and checks every erased step against ordinary capture-checked substitution. At 101 steps the maximum selected chain has 101 events for the identities and one event for the unused arguments. The §6 comparison matches all labels, including the two special symbols for e, after 14 versus 21+4 steps. The phase inequality was evaluated on 105392 integer cases.

For Lean 4.33.1, from `formal/` with the pinned toolchain and one thread,

```sh
python3.12 -B ../experiments/slow-targets/trace.py --stdin | lake env lean --stdin
```

The generated input uses the previous SKI lemmas plus a new symbolic application stack in the input stream. I checked the meaning of `phase` for any positive starting length and restart length (the Lean indices are one less), arbitrary closed code and last argument. `restart` specializes to the tested compilation of a constant returning an arbitrary closed B, with an actual β reduction to B applied to the original call. `twoRuns` checks the arithmetic with strict inequality before crossing. `minimum` uses costs and powers already converted to ticks and incorporates rounding. Lean passed without warnings. The first three use only `propext` and `Quot.sound`, and `minimum` also uses `Classical.choice`. This checks no general residual theorem, box argument, controller installation or counting theorem in Lean. No new axiom or proof hole was added.

The post-commit clean reproduction and branch receipt belong on the linked issue. No full formal build or publication build is part of these checks.
