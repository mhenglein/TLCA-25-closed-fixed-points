# Replaying the bare observation and simultaneous address tests

28 December 2026 · [Plan](bare-plan.md) · [Bare head](bare.md) · [One address](patterns.md) · [Review](../../reviews/interior28/bare.md)

Base main `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent draft #196 `996fb2e387bd2bb754b3f27cf5e88694c5cc582a`. Deterministic calculations with Python 3.12.5 and Lean 4.33.1. From the repository root run

```sh
LEAN_NUM_THREADS=1 python3.12 -IB experiments/interior28/barechecks.py --build
python3.12 -IB experiments/interior28/barechecks.py --extract Paint9
```

[Runner](../../experiments/interior28/barechecks.py) · [Manifest](../../results/interior28/bare/checksums.tsv) · [Transcripts](../../results/interior28/bare) · [Earlier inputs as edits](../../results/interior28/bare/trials.json)

The two fenced Lean programs reproduce the exact final stdin sources. The runner checks hashes and exit statuses for all 16 inputs, compiles both final programs and runs leanchecker outside the repository. The extra command prints the selected input. No imports are added to the library.

| Inputs | Test outcome |
| --- | --- |
| Spine, Spine2 | Missing namespace import, then a cast at a marked application and a missing binder case. Expected diagnostics. |
| Spine3, Spine4 | The open factorization and identity proof, then the actual continuing-stage check. |
| Spine5, Spine6 | One zero output of G and the two probes, then successive observations. |
| [Spine7](Spine7.md) | Includes the display test under the actual minimum assumptions. |
| Paint, Paint2, Paint3 | Definitions and renaming lemmas. First substitution proof failed on dependent equality and a biconditional outside an implication. Both fixed in Paint3. |
| Paint4 | Pull an application address back through a weak head step. |
| Paint5, Paint6 | A missing binder type in the path predicate blocks the first test. The next also generalizes the endpoint of the path induction. |
| Paint7, Paint8 | Finite budgets, then the combined input with an incorrectly qualified weakening lemma. |
| [Paint9](Paint9.md) | Address theorem for actual untyped readings with identity interpreted as operator equality. |

Five diagnostics are expected, including the cascading errors in Paint5. The 11 successes use no proof placeholders. The choice of actual permanent wait, use of the recursion theorem, set counts and word argument are ordinary mathematics. No conclusion that a switch exists, that the identity is decidable for *all* two-point stabilizers, or that a third solution follows has been checked or claimed.
