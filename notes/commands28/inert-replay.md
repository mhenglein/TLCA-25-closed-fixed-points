# Direct checks for comparisons and two-input selection

28 December 2026 · [Comparison](three-rows.md) · [Selection](zeros.md) · [Feedback](restricted.md) · [Critical review](../../reviews/commands28/restricted.md)

Main base `2d6fe3160a8816a06a16f183d0a870122a509a89`. Draft #196 parent `aa9cdcd53fad39222d3c30352e1c077ba4d802b2`. Lean 4.33.1 and Python 3.12.5. Fixed inputs, no random choices. Run from the repository root

```sh
LEAN_NUM_THREADS=3 python3.12 -IB experiments/commands28/inertchecks.py --build
python3.12 -IB experiments/commands28/inertchecks.py --extract InImage
```

[Replay](../../experiments/commands28/inertchecks.py) · [Manifest](../../results/commands28/inert/checksums.tsv) · [Intermediate edits](../../results/commands28/inert/trials.json) · [Transcripts](../../results/commands28/inert)

The first command verifies source and transcript hashes, repeats every stdin check with warnings as errors and checks four final inputs by file compilation and leanchecker in temporary directories. Source blocks have individual hashes. Extracting a named trial joins the blocks and earlier definitions as recorded by the replay script. The manifest hashes are for these complete inputs. The intermediate file records changes to lines of the main inputs so the diagnostics can be reproduced without copying whole proofs.

* Bare uses [Swap](Swap.md). Fork adds [Variants](Variants.md). Three appends [Shape](Shape.md), [Selector](Selector.md) and [Counts](Counts.md). [Radius](Radius.md) is an independent integer arithmetic check with empty successful stdout.
* SeedOne omitted a result type on a closed decoder. SeedTwo fixes it. SeedShape and SeedMany exposed implicit argument, identifier and recursion errors. SeedSeparation, in [Normal](Normal.md), uses explicit rigidity and strong induction on the common reduct.
* Pairs and PairOK diagnose a fixed type index, constructor ambiguity and a missing induction premise. TrueTwo then exposed ambiguous Zero notation. InertTwo appends [Single](Single.md) to SeedSeparation with all three corrections.
* Batch generalizes the substitutions. Transfer adds the uniform bound. The complete extension is [Simultaneous](Simultaneous.md). InImage combines that proof with [the earlier construction](Together.md) and [the new classifier and lift](Installed.md). NewWrap and FullWrap stop at the exact kernel and the full lift equivalence respectively.
* The TrueTwo text file displays a whitespace-only line as [2 spaces]. Replay restores those two spaces before checking the original hash. An expected failure must fail with exactly the recorded diagnostic. Any recovery axiom in such a transcript is rejected from successful runs. The kernel checks cover Three, Radius, InertTwo and InImage. These are formal proofs of their displayed statements. The metric cross-check and ordinary interpretations remain separate.
