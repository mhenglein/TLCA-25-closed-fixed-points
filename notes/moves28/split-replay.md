# Replay the open first-field test

29 December 2026 · [Proof](split.md) · [Limits](split-limits.md) · [Review](../../reviews/moves28/split.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `c7e203bf798e168ca6b449758c9c92b3991c7f7c`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/splitchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/splitchecks.py --extract Fork7 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/splitchecks.py) reconstructs [Switchback3](Switchback3.md) as in [its replay](reverse-replay.md). It appends [Fork7](Fork7.md) with one blank line. The [manifest](../../results/moves28/split/checksums.tsv) records hashes of all seven inputs and transcripts. The [other inputs](../../results/moves28/split/trials.json) are zero-based, half-open line edits against a named parent. Apply changes in reverse order.

Fork1 exposes two failed rewrites in the change of signal. Fork2 checks that exclusion. Fork3 uses an ill-typed substitution for terms with a single free name. Fork4 supplies the correct function and checks the lifted head. Fork5 checks the split reduction and both substitutions. Fork6 attempts induction with a fixed target index. Fork7 generalizes that target and proves the full first-field conclusion. The [review archives](../../results/moves28/split) record the scope checks.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
