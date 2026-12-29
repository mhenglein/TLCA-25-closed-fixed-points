# Replay the changed signal argument

29 December 2026 · [Proof](signal.md) · [Limits](signal-limits.md) · [Review](../../reviews/moves28/signal.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `ba35d4b40cba5749df9b07bd3c56273801275a39`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/signalchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/signalchecks.py --extract Third11 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/signalchecks.py) reconstructs [Relay9](Relay9.md) as in [its replay](relay-replay.md). It appends [Third11](Third11.md) with one blank line. The [manifest](../../results/moves28/signal/checksums.tsv) records hashes of all eleven inputs and transcripts. The [other inputs](../../results/moves28/signal/trials.json) are zero-based, half-open line edits against a named parent. Apply changes in reverse order.

Third1–2 test the three-argument probe with a fixed signal. Third3–4 allow arbitrary extra arguments and arbitrary inputs whose first projection has the right shape. Third5 checks simulation in both directions. Third6 needs explicit arguments to a rigidity lemma. Third7 proves the normal label statement. Third8 sets up the printer. Third9 needs a typed rigidity hypothesis and substitution of the endpoint equations for termination. Third10 retains a termination trace. Third11 removes that trace and proves the observation theorem. The [archives](../../results/moves28/signal) include independent controls, earlier objections and the corrected readings.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
