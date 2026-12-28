# Replay the exact mixed prices

28 December 2026 · [Argument](ladder.md) · [Scope](../../reviews/commands28/ladder.md) · Base 6a9f03af76bb1731343abb011199df1e4618fa71

Use the revision in the [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150) handoff and a clean checkout. Lean 4.33.1, Python 3.12. All tests are deterministic. No additional libraries or seeds. Run from the repository root.

    LEAN_NUM_THREADS=1 python3.12 -IB experiments/commands28/ladderchecks.py --build
    python3.12 -IB experiments/commands28/ladderchecks.py --extract Positive1 | (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
    python3.12 -IB experiments/commands28/tag_replay.py
    python3.12 -B scripts/check.py

Run scripts/reproduce.py on a clean committed checkout with an external output directory to check the project's separate baseline. It does not rerun this result. The [runner](../../experiments/commands28/ladderchecks.py) takes the original [Moving](Moving.md) and appends the source block in [ClassMin](ClassMin.md). That suffix reuses definitions from the original Lean input. The one-sided size step adapts [Payload](../../formal/FrontierResearch/Payload.lean) by dropping the old exclusion and recording the reduct on the selected side twice. No new permanent modules are needed.

[Manifest](../../results/commands28/ladder/checksums.tsv) · [reconstruction patches](../../results/commands28/ladder/trials.json) · [final dependency queries](../../results/commands28/ladder/Positive1.txt). As in the [earlier replay](price-replay.md), every intermediate input is recoverable by --extract. The runner compares transcripts and hashes, then compiles the final input outside the checkout and rechecks the generated module in leanchecker. Its named results use at most propext, Classical.choice and Quot.sound. The named final minimum-price result is conditional on the [same numerical program](price.md#3-generating-actual-syntax).

* Surface covers the pending classifier. Bill needed a qualified Deliver.pack. Bill1 proves exactBill. Minimum proves the class minimum and the complete mixed price set. Pipeline proves the operator shift and TwoExtra the additive bound for these witnesses. Turning extends the shift to an open test and rotates a composition. KeepLeft specializes the size argument. Positive needed Y as an explicit varying argument to the recursive theorem. Positive1 closes the zero case and fixes the inherited documentation about avoiding the list. Bill and Positive are expected failures, each superseded by a checked repair.
* The first Python replay failed because [the archived script](../../experiments/commands28/raw_tag_control.py) ran the tests for heights 0–2 only while its log also included a separate follow-up at 3 and 4. The runner now uses [the full driver](../../experiments/commands28/tag_replay.py) to restore the missing calls with --archived and verifies the entire [old transcript](../../results/commands28/ladder/raw_tag_control.txt). That output is **superseded**. The first implementation had a substantive substitution bug. The same driver without --archived runs both corrected reductions. See [the corrected results](../../results/commands28/ladder/tag_replay.txt) and [scope and limits](../../reviews/commands28/tag-test.md). Neither search result is a premise of the Lean proof.

Only Bill prints two whitespace-only diagnostic lines. The runner checks its original byte hash and removes line-end blanks for the committed transcript. All other logs are compared verbatim.
