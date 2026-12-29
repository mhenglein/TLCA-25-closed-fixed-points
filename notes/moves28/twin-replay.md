# Replay the arbitrary-parameter collision theorem

29 December 2026 · [Proof](twin.md) · [Limits](twin-limits.md) · [Review](../../reviews/moves28/twin.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `c16f9619f2e43e49d4996e7e9dc836c3150212a9`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/twinchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/twinchecks.py --extract Twin21 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/twinchecks.py) restores the Flexible and Canonical imports, then [Fresh12](Fresh12.md), [Sail9](Sail9.md), [Veil20](Veil20.md) and [Twin21](Twin21.md) separated by blank lines. [Line edits](../../results/moves28/twin/trials.json) to a named parent reconstruct the other inputs. Apply zero-based half-open changes in reverse order. The [manifest](../../results/moves28/twin/checksums.tsv) records hashes of every input and transcript. The three worker archives in [results](../../results/moves28/twin) preserve the different readings, including superseded attempts, as hashed lines with private paths normalized.

There are 32 strict transcript comparisons. Sixteen successful inputs require fresh strict compilation and leanchecker replay. Sixteen diagnostics must fail exactly as recorded.

* Twin1–5 develop liveness and exclusion of two incompatible projections. Twin1 needed transport in both directions. Twin3 and 4 failed at substitution and dependent induction. Twin6–9 check the two-term projection, substitution and lifting. Twin6 and 8 had naming or elimination errors. Twin10–14 prove lifting up to a local variable, the depth test, and liveness under binders. Twin10 and 11 failed at binder and pair syntax. Twin15–18 handle synchronization and smaller joins. Twin15 and 16 had tactic or field notation errors. Twin19–21 establish the raw operator, precise kernel and finite-count consequence.
* Guard1–7 append to Fresh12. Guard1 and 2 confuse the index with the old value. Guard3–6 record namespace, equality, deterministic heartbeat and application errors. Guard7 reaches an intermediate stage shape but fails dependent elimination. Guardweaker is the conditional proof. EraseBoth is a standalone erasure control with a silent strict transcript and kernel check.
* TwinRead and OnlyAt append the reviewer's expanded readback and independent finite-anchor proof to Twin21. Their transcripts and the nine control transcripts were compared with the archived runs.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
