# Replay the finite menu argument

29 December 2026 · [Proof](display.md) · [Limits](display-limits.md) · [Review](../../reviews/moves28/display.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `b40a0071e37ce0d98d1c15bd21eed9b201ef9347`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/displaychecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/displaychecks.py --extract Cascade7 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/displaychecks.py) reconstructs [Pinch5](Pinch5.md) as in [its replay](pinch-replay.md). It appends [Cascade7](Cascade7.md) with one blank line. The [manifest](../../results/moves28/display/checksums.tsv) records hashes of all seven inputs and transcripts. The [other inputs](../../results/moves28/display/trials.json) are zero-based, half-open line edits against a named parent. Apply changes in reverse order.

All seven inputs are positive. Cascade1 checks final arguments and early menus. Cascade2 handles closure and descent. Cascade3 gives a uniform injection away from the exceptional point. Cascade4 handles direct self-calls. Cascade5 generalizes the last-argument result to every term equal to Ω with two arguments. Cascade6 proves uniqueness and preservation under reduction. Cascade7 checks finite bases and an explicit directed return. The [archives](../../results/moves28/display) contain two reviews with paths normalized. Extract a reviewer source by concatenating its text lines. Use the same strict stdin command from formal. These supplementary controls are outside the seven main inputs.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
