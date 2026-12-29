# Replay the one-print injection

29 December 2026 · [Proof](once.md) · [Limits](once-limits.md) · [Review](../../reviews/moves28/once.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `c492187eaa3010b095bfee2f27c12cc1ff0e18c0`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/oncechecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/oncechecks.py --extract Once3 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/oncechecks.py) reconstructs the [Twin21](Twin21.md) input as in [its replay](twin-replay.md). It then adds [Once3](Once3.md) with one blank line. The [manifest](../../results/moves28/once/checksums.tsv) records hashes of every input and transcript. The [other inputs](../../results/moves28/once/trials.json) are zero-based, half-open line edits against a named parent. Apply the changes in reverse order. A JSON string in place of a text transcript preserves exact whitespace.

There are ten strict transcript comparisons with six fresh compilations and kernel replays. The other four inputs must fail with exactly the recorded diagnostics.

* Last1 shifts the data and reads the level-one items. Last2–3 compare the last items above the variable, correcting a generalized equality in an induction case. Last4 adds all outer cases.
* Line1 moves the W34 projection to a table commuting with substitution. Line2–3 add the two-step packet code and the conditional injection. Line2 needed renaming simplified inside K.
* Once1–3 instantiate the table, correct a namespace opening, simplify an option renaming and supply the actual data to the closed row lemma. Only Once3 asserts the final count. The two independent reviews are retained as hashed lines with private paths normalized.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
