# Replay the fixed probes with a varying parameter

28 December 2026 · [Proof](rows.md) · [Test history](moving.md) · [Review](../../reviews/moves28/rows.md)

Use the checkout containing these files. Base 2d6fe3160a8816a06a16f183d0a870122a509a89, parent a136b9304ae5c12e7e50ea5455e628862a702483, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. Versions used were Lean 4.33.1 at 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and Python 3.12.5. Inputs are deterministic with no seed or time assumption.

From the root run

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/rowschecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

For just the combined theorem after the dependency build run

```sh
python3.12 -IB experiments/moves28/rowschecks.py --extract Surface13 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [manifest](../../results/moves28/rows/checksums.tsv) records hashes of all 39 retained inputs and their strict stdin transcripts. [The runner](../../experiments/moves28/rowschecks.py) reads eight fenced inputs including [the full theorem](Surface13.md) and applies the [exact line replacements](../../results/moves28/rows/trials.json) to reconstruct intermediate versions. Use `--extract NAME` for any of the 39. There are 27 successful strict runs. For 13 of these including Surface13, the runner also compiles a fresh object, compares its output and requires independent kernel replay via leanchecker. A further 12 inputs must exit unsuccessfully with their recorded diagnostics. Every stdin transcript is compared byte for byte. JSON strings preserve any trailing spaces. Failed attempts document repairs and carry no mathematical weight.

The separate worker archives under [rows](../../results/moves28/rows) keep original files as lists of lines including line endings, with SHA-256 for each original. These include provisional questions, earlier notation, historical diagnostics, and standalone checks. They overlap the manifest and are not an additional number of verified theorems. Where only a historical log survived, no replay of a missing input is claimed. Use the proof, [audit](../../reviews/moves28/rows.md) and [independent verdict](../../reviews/moves28/rows-independent.md) for the final scope.

Run `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed pin with a new output directory for the separate E001–E003 reproduction. Neither that reproduction nor the research gate performs these Lean checks. No full-library formal gate is claimed.
