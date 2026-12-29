# Replay the whole-input test

29 December 2026 · [Proof](naked.md) · [Limits](naked-limits.md) · [Review](../../reviews/moves28/naked.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `54006c3bd6b132213a212ad31bd13aaf9bbe63df`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/nakedchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/nakedchecks.py --extract Naked6 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/nakedchecks.py) reconstructs [Third11](Third11.md) as in [its replay](signal-replay.md). It appends [Naked6](Naked6.md) with one blank line. The [manifest](../../results/moves28/naked/checksums.tsv) records hashes of all six inputs and transcripts. The [other inputs](../../results/moves28/naked/trials.json) are zero-based, half-open line edits against a named parent. Apply changes in reverse order.

Naked1 failed the strict linter. Naked2 checks the substitution and size arguments. Naked3 and Naked4 show the implicit argument issues in the cancellation proof. Naked5 exposes a binder in the repaired definition. Naked6 supplies this binder explicitly and checks the full proof including the two probes. The [review archives](../../results/moves28/naked) retain the objections and their resolution.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
