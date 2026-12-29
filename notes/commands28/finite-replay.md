# Replay the finite-support proof and its controls

28 December 2026 · [Argument](finite.md) · [Exterior](front.md) · [Selection](finite-choice.md) · [Review](../../reviews/commands28/finite.md) · Prior revision 5e3ef53e73658b94db3402e7d4e75ddb9f864e3b

Run in a clean checkout of the revision linked in the [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150) handoff. Python 3.12 and Lean 4.33.1. No extra Python dependencies.

    LEAN_NUM_THREADS=1 python3.12 -IB experiments/commands28/rankchecks.py --build
    python3.12 -IB experiments/commands28/rankchecks.py --extract ExteriorAll | (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
    python3.12 -IB experiments/commands28/rankchecks.py --extract TopSpec | tail -80
    python3.12 -IB experiments/commands28/ranks.py
    python3.12 -IB experiments/commands28/rerank2.py
    python3.12 -IB experiments/commands28/rerank.py | diff -u results/commands28/finite/rerank.txt -
    python3.12 -B scripts/check.py

## Lean inputs

The [runner](../../experiments/commands28/rankchecks.py) builds six modules with dependencies. It appends the [Positive input](Positive.md) to the exact [Fee2 input](surface-replay.md). It appends [Exterior](Exterior.md) to Positive to give the final input ExteriorAll. All other full inputs are recovered from [line replacements](../../results/commands28/finite/trials.json), in file order. Line numbers in a replacement are zero-based half-open intervals in the parent, applied from the last change backwards. Use --extract with a name in the [manifest](../../results/commands28/finite/checksums.tsv) to see that whole input, including imports. The runner compares each SHA-256 and exact transcript. It compiles eleven inputs to temporary modules for leanchecker and compares their successful elaborations with the stdin runs.

There are 39 full inputs. Of these 27 must elaborate with warnings as errors, and 12 must reproduce specific diagnostics. The latter are included to distinguish a broken attempt from negative mathematical evidence. Cap, Cap2, Cap3 precede Cap4. Sparse, TightRun, IndexRaise, BoundAvoid, Barricade, BoundItems and Sealed are paired with repairs ending in 2. They concern elaboration, induction indices, dependent instances and unused section variables. WholePair accidentally included a mathematical premise as a line outside a declaration while extracting a review. WholePair2 omits that stray line and checks the conditional result.

RawHeld checks the head path. RawHeldBad reproduces the last unfinished equality for postBody_apply and Exterior contains its repair. The [earlier diagnostics](../../results/commands28/finite/loop-drafts.json) remove the common Positive report and local path. For several discarded intermediate edits only those diagnostics survive. The runner replays the saved head and last attempt. The two blank lines with padding in the TightRun transcript are stored losslessly in a JSON string.

The earlier versions use the negative stage test. Sealed2 and Positive use the positive version. OnlyZero and PaidOracle give the zero-price base and transport controls. WholePair2 is the directed conditional comparison. PickHold and TopHold use the Fit prefix through line 5550. TopFinal adapts the head proof to the positive gate and TopSpec instantiates it at both actual generators. MajControl and CumControl transport the target and check the cumulative version of the overestimate. For reviewer scratch names, use the [review mapping](../../reviews/commands28/finite.md). No Lean control claims an unconditional proof of the full question.

The [21 smaller inputs](../../results/commands28/finite/fronts.json) use a temporary module compiled from Positive. Apply each set of line replacements to the text formed by import Proved, two newlines and the Exterior block. There are ten successful checks and eleven expected diagnostics, including a declaration lookup, failed elaborations and the initial path-depth mistake. The runner checks source and output digests and exact transcripts. It tests the final direct argument both ways, with a saved module and as one combined input.

## Bounded computation

[Direct syntax and independent tree recursion](../../experiments/commands28/ranks.py) evaluate the completed erasure at ranks 0–3. Initial counts are 1, 6, 100 and 5,832 stages with one marked position each. The normalizer contracts structural beta and ranked Y openings and works under binders. A separate tree recursion has neither variables nor substitution. Both constructions agree. The check also exercises 96 schedules with seed 281819 and 12 further tail widths. See the [transcript](../../results/commands28/finite/ranks.txt).

[Further completions](../../experiments/commands28/rerank2.py) check every structurally distinct stage present at each of those four starting ranks with each extra rank from zero to two. The 1, 4, 10 and 18 distinct stages give 99 additional comparisons of width and surviving marks. The [first version](../../experiments/commands28/rerank.py) traversed without the added memoization. Both give the same [transcript](../../results/commands28/finite/rerank2.txt). The replay script checks all three source hashes and both receipts for the supplementary check but only executes the faster version. The slower command above exercises the earlier code separately. The counts concern only the specified erasures and schedules. [The rank note](ranks.md) preserves the earlier attempt. [The direct proof](front.md) handles arbitrary reductions, scopes and costs independently of the finite experiments.
