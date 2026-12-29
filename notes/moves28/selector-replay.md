# Replay the selector and the Curry injection

29 December 2026 · [Proof](selector.md) · [Limits](selector-limits.md) · [Review](../../reviews/moves28/selector.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `1d95f28113e1e4ecc72f6623b73fbd9445a69743`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/selectorchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/selectorchecks.py --extract Sail9 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/selectorchecks.py) restores [Fresh12](Fresh12.md), one blank line, then [Sail9](Sail9.md). Other inputs come from [line edits](../../results/moves28/selector/trials.json) to a named parent. Apply the zero-based half-open line replacements in reverse order. [The manifest](../../results/moves28/selector/checksums.tsv) records hashes of all inputs and transcripts. The three worker archives in [results](../../results/moves28/selector) preserve notes, reviews and available controls as hashed lines with private paths normalized.

There are 17 strict transcript comparisons, with 14 successful inputs also requiring fresh compilation and leanchecker replay.

* Sail1–3 cover the correspondence, common-value restriction, intersection and concrete Curry recursions. Sail4 had an extra tactic after a goal closed. Sail5–9 cover the corrected shape checks, literal peeling, mixed stages, strict descent, supplier and final statements.
* Protect and Corr check the protected path for every row and the independent selector correspondence. The archived worker logs include summaries. The manifest uses the full strict transcripts from rerunning their compositions.
* Picked1 and Picked3 give fixedness and the repaired Ω comparison. Picked2 invokes an unavailable helper. Picked4 records an integrator assembly error, omitting the helper proved in Picked3. PickedGood4 includes that helper and Picked5 adds the final comparison. All five correctly assembled worker trial transcripts match their archived logs.

Diagnostics count only when the exact expected failure is reproduced. There is no silent fallback to a weaker check. The inherited proof uses ordinary Lean axioms including Classical.choice. No sorryAx is accepted on successful inputs.

Run `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
