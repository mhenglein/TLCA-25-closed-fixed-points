# Replay the recursive printer

29 December 2026 · [Proof](inner.md) · [Limits](inner-limits.md) · [Review](../../reviews/moves28/inner.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `602600db5ac71c040d129a56912f914adb7b7759`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/innerchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/innerchecks.py --extract Glove8 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/innerchecks.py) prepends imports of Interpret and Injective and the complete [previous source](Fresh12.md) to the [new fragment](Glove8.md). Other sources are reconstructed by [line edits](../../results/moves28/inner/trials.json). Each edit describes a half-open zero-based interval of the original lines and replacement lines. Apply in reverse order. Use `--extract NAME` with any name in the [manifest](../../results/moves28/inner/checksums.tsv), which records input and transcript hashes. JSON string encoding handles empty output or trailing spaces.

All 15 entries require exact transcript comparison. Thirteen require successful strict stdin elaboration, fresh compilation and leanchecker replay. Two control attempts require the stored diagnostics. Glove1–Glove8 all pass. They successively establish the anchor, the two recursive families, the actual printer, the enumeration and cuts, the smaller comparisons, two descents, the exact kernels and the final conjunction. Esc1, Esc2, Map3, Map4 and MapEnd are separate successful controls. Map1 and Map2 are the failed attempts at substitution and final reflexivity. A missing build artifact at the first local Map4 replay was built before rerunning. The listed dependencies include it.

The four [worker archives](../../results/moves28/inner) include early objections, control inputs, later proofs and the independent review. Files are stored as lines with hashes after normalizing private paths. The original reviewer wrapper error is recorded in the review, followed by a strict successful rerun.

From a clean committed checkout use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` for the E001–E003 reproduction and repository gate. This is separate from the Lean replay. No full-library formal gate is claimed.
