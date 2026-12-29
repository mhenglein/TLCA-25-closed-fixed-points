# Replay the two open equations

29 December 2026 · [Proof](axes.md) · [Limits](axes-limits.md) · [Review](../../reviews/moves28/axes.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `6ec0847ed122082610458cbcce617439f815e007`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/axeschecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/axeschecks.py --extract Pivot10 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/axeschecks.py) reconstructs [Streak13](Streak13.md) as in [its replay](branches-replay.md). It appends [Pivot10](Pivot10.md) with one blank line. The [manifest](../../results/moves28/axes/checksums.tsv) records hashes of all thirteen inputs and transcripts. The [other inputs](../../results/moves28/axes/trials.json) are zero-based, half-open line edits against a named parent. Apply changes in reverse order.

* Pivot1 checks the new relation. Pivot2 unnecessarily generalizes one variable. Pivot3 checks movement and specialization. Pivot4 misses the import of `ends`. Pivot5 verifies the new list comparison.
* Pivot6 verifies the iteration invariant. Pivot7 expects an equality with the old variable after generalizing the goal, repaired in Pivot8. That version proves necessity even at exponent zero.
* Pivot9 leaves the substitution through the new list unsolved. Pivot10 proves it first for arbitrary fields, then specializes them. It checks both open equations at one, and the classification.
* The [first review](../../results/moves28/axes/Axes-archive.json) also supplied three short inputs appended individually to Pivot10. AxisBridge1 fails on namespace resolution, AxisBridge2 on reflexivity and congruence, and AxisBridge3 proves the closed specialization of `power`. The [second review](../../results/moves28/axes/Unit-archive.json) uses the final Pivot10 source directly.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
