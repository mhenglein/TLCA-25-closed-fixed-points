# Replay the diagonal supplier

28 December 2026 · [Proof](diagonal.md) · [Controls](diagonal-limits.md) · [Review](../../reviews/moves28/diagonal.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `7b4258aa4f379d1abf02faee52566507399e7c96`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. The inputs used Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Python 3.12.5. No time, random seed, or external service is involved.

From a checkout containing these files run

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/diagonalchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

For the combined theorem after the build run

```sh
python3.12 -IB experiments/moves28/diagonalchecks.py --extract Diag14 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/diagonalchecks.py) prepends the import of FrontierResearch.ZeroReturn.Sequence and the entire [Surface13 source](Surface13.md) to [Diag14](Diag14.md). It uses the two source hashes and [line edits](../../results/moves28/diagonal/trials.json) to reconstruct every tested input. Use `--extract NAME` with any name in the [manifest](../../results/moves28/diagonal/checksums.tsv) for its full Lean source. The manifest records hashes of all inputs and strict stdin transcripts, including expected diagnostics. Transcripts containing trailing spaces are saved as JSON strings.

There are 26 entries. Of the 14 successful inputs, 13 also require a fresh compilation to a temporary file and independent object replay with leanchecker. Diag1 was an intermediate strict stdin check. The other 12 entries require nonzero exit and the recorded diagnostic. These include the wrong family equation, an incorrect number of root contractions, the difference between a sequence of terms and a term, orientation errors and failed elaborations. Failed inputs have no mathematical force.

The four worker archives hold original notes, source fragments and earlier logs with per-file hashes. Each file is encoded as lines preserving line endings. Combined strict tests in the manifest use the actual sources, including the reconstructed Scope1 and Scope2 lines preserved in the worker's comments. Older working notes and earlier logs that lack a full input are retained separately. The ContextChecks run includes ProfileTest and the four ContextA fragments. There is no separate claim for an unavailable historical input.

Run `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout with a new directory for the E001–E003 reproduction and repository gate. This is separate from the Lean replay. No full-library formal gate is claimed.
