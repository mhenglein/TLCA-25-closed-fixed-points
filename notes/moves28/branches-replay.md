# Replay the genuine branch theorem

29 December 2026 · [Proof](branches.md) · [Limits](branches-limits.md) · [Review](../../reviews/moves28/branches.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `d175703b776b3c4a66b73d56f0377aad02e4d8cb`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/brancheschecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/brancheschecks.py --extract Streak13 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/brancheschecks.py) reconstructs [Fork7](Fork7.md) as in [its replay](split-replay.md). It appends [Streak13](Streak13.md) with one blank line. The [manifest](../../results/moves28/branches/checksums.tsv) records hashes of all thirteen inputs and transcripts. The [other inputs](../../results/moves28/branches/trials.json) are zero-based, half-open line edits against a named parent. Apply changes in reverse order.

The generalization of the table starts from [Stage](../../formal/FrontierResearch/FixedTraces/Stage.lean), [Track](../../formal/FrontierResearch/FixedTraces/Track.lean) and [Select](../../formal/FrontierResearch/FixedTraces/Select.lean), Git blobs `e7de750a14ddb33db0560dbae0e8dc2a5faffa76`, `aa9df378366567798530b22a9c7aad87f9c5b8df` and `20a38811664fe58901761b4715cfbab8ce629dae`. The comparison adapts [Fresh12](Fresh12.md). The new declarations have their own namespace and leave the library unchanged.

* Streak1 checks the open fields. Streak2 and Streak4 expose constructor-name conflicts in the relation and the binder statement, repaired in Streak3 and Streak5.
* Streak6 fails to rewrite one composed renaming of a label. Streak7 checks the bridge from the actual split reductions.
* Streak8 has a constructor-name conflict and uses a nonexistent projection in the identity step. Streak9 checks literal peeling, Streak10 the surviving free head, and Streak11 the early and late alternatives.
* Streak12 fixes the endpoints too early in the recursive declaration. Streak13 quantifies them within the theorem and checks the application to both orientations of the actual open test.

The [review archives](../../results/moves28/branches) include the initial objections and follow-up checks.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
