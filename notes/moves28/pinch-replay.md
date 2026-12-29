# Replay the prescribed singleton fibre

29 December 2026 · [Proof](pinch.md) · [Limits](pinch-limits.md) · [Review](../../reviews/moves28/pinch.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `867317491cb3c1c1a7c4f4479927c6bb8ee12519`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/pinchchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/pinchchecks.py --extract Pinch5 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/pinchchecks.py) reconstructs the [Nest6](Nest6.md) input as in [its replay](nest-replay.md). It adds [Pinch5](Pinch5.md) with one blank line. The [manifest](../../results/moves28/pinch/checksums.tsv) records hashes of every input and transcript. The [other inputs](../../results/moves28/pinch/trials.json) use zero-based, half-open line edits against a named parent. Apply changes in reverse order.

All five strict transcripts must match, with a separate compilation and kernel replay of each. Pinch1 checks descent with packet endpoints allowed. Pinch2 checks actual exposure under the binder. Pinch3 checks the three kinds of residuals and reflection of the tag. Pinch4 checks the prescribed label and the closed supplier. Pinch5 removes the full outer selector hypothesis for the necessary condition. Both [reviews](../../results/moves28/pinch) are retained as hashed lines with private paths normalized.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
