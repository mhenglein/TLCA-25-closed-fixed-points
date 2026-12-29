# Replay the comparison with a varying operator

29 December 2026 · [Proof](reverse.md) · [Limits](reverse-limits.md) · [Review](../../reviews/moves28/reverse.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `5ab733ab0b266948f7c8f6fad26c6b36d7bf257c`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/reversechecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/reversechecks.py --extract Switchback3 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/reversechecks.py) reconstructs [Naked6](Naked6.md) as in [its replay](naked-replay.md). It appends [Switchback3](Switchback3.md) with one blank line. The [manifest](../../results/moves28/reverse/checksums.tsv) records hashes of all three inputs and transcripts. The [other inputs](../../results/moves28/reverse/trials.json) are zero-based, half-open line edits against a named parent. Apply changes in reverse order.

Switchback1 checks the comparison of the two calls, including a true-mode program on the left. Switchback2 includes the varying-operator result but uses an unavailable tactic in the last corollary. Switchback3 uses an explicit contradiction proof there. The [review archives](../../results/moves28/reverse) retain the failed discriminator and the checks on the direction of comparison.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
