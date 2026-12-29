# Replay the double selection and missing anchors

29 December 2026 · [Proof](nest.md) · [Limits](nest-limits.md) · [Review](../../reviews/moves28/nest.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `658c6fa2cc9bc53ae3fe2da76c662a889227fead`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/nestchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/nestchecks.py --extract Nest6 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/nestchecks.py) reconstructs the [Gap2](Gap2.md) input as in [its replay](arc-replay.md). It then adds [Nest6](Nest6.md) with one blank line. The [manifest](../../results/moves28/nest/checksums.tsv) records hashes of every input and transcript. The [other inputs](../../results/moves28/nest/trials.json) use zero-based, half-open line edits against a named parent. Apply changes in reverse order. JSON strings preserve any transcript with trailing whitespace.

All six strict transcripts must match, with three compilations and kernel replays and three expected failures. Nest1 generalizes the two endpoint tests to an arbitrary lambda over Ω with two arguments. Nest2 needed the recursive arguments to be generalized. Nest3 attempted a reserved identifier. Nest4 unfolded the wrong substitution. Nest5 completed the stable set and Nest6 checked the literal selector, missed anchors and injection. Two [review archives](../../results/moves28/nest) retain the first and final verdicts as hashed lines with private paths normalized.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
