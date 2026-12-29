# Replay the exact mixed thresholds

29 December 2026 · [Proof](sharp.md) · [Limits](sharp-limits.md) · [Review](../../reviews/moves28/sharp.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `8ad4d605b5e508329277557624e4f1cd5d7ab23f`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/sharpchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/sharpchecks.py --extract SpanAt7 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/sharpchecks.py) reconstructs [Shifted7](Shifted7.md) as in [its replay](moving-replay.md). It appends [SpanAt7](SpanAt7.md) after one blank line. The [manifest](../../results/moves28/sharp/checksums.tsv) records hashes of all ten inputs and transcripts. The [trial file](../../results/moves28/sharp/trials.json) contains zero-based half-open line edits against named parents. Apply edits in reverse order.

* SpanAt1 checks the joint body and crossing rules. SpanAt2 fails on an unused variable under strict checks. SpanAt3 verifies the equal-depth construction. SpanAt4 adds the mixed spectrum, lower bound and concrete example.
* SpanAt5 checks the new step and both substitutions. SpanAt6 proves the exact variant and closed comparison. SpanAt7 connects both iterations to literal applications of the respective closed combinators.
* [First reviewer](../../results/moves28/sharp/Sharp-archive.json) inputs OmegaPeel, LayeredAt and PairApp are Shifted7 followed by omega_peel.append.src, and SpanAt4 followed separately by layered_at.append.src or pair_app.append.src. OmegaPeel is stored as edits to SpanAt1 for reconstruction in the same graph. The namespace diagnostic before the successful layered check was recorded as a note only. The standalone SpanAt4 and SpanAt7 reviewer transcripts match the main transcripts byte for byte.
* The [second review](../../results/moves28/sharp/DiagonalMerge-archive.json) records the first five attempts, assessment of SpanAt4 and readback after the variant and actual application bridge.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
