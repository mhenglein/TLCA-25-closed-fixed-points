# Replay the untagged Ω tests

28 December 2026 · [Proof](isolation.md) · [Limits](isolation-limits.md) · [Review](../../reviews/moves28/isolation.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `199071ea4e2fed88a82748ec51718b68d79b6801`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/isolationchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/isolationchecks.py --extract Bare12 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/isolationchecks.py) reads the complete [source](Bare12.md). Other sources are reconstructed by [line edits](../../results/moves28/isolation/trials.json). Each edit describes a half-open zero-based interval of the original lines and replacement lines. Apply in reverse order. Use `--extract NAME` with any name in the [manifest](../../results/moves28/isolation/checksums.tsv), which records input and transcript hashes. JSON string encoding handles empty output or trailing spaces.

All 22 entries require exact transcript comparison. Thirteen require successful strict stdin, fresh file compilation and leanchecker replay. Nine require unsuccessful elaboration and the recorded diagnostic. These include unknown names, generalizing the wrong term, local rewriting, a missing type, a redundant tactic and the first abstraction probe. AbProbe reconstructs the omitted import opening and final reflexivity line from the reviewer's correction, with a fresh transcript. The excerpt of the historical diagnostic is retained separately. The successful combined input uses the exact abstraction suffix. Failed proof attempts carry no negative mathematical conclusion.

The five [worker archives](../../results/moves28/isolation) preserve notes, disagreements, corrections, source fragments and earlier logs as per-file records of lines including endings and hashes. Private scratch and checkout prefixes have been replaced by relative paths. The original full Bare11 audit and first two control branches are separate from the final combined proof.

From a clean committed checkout use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` for the E001–E003 reproduction and repository gate. This is separate from the Lean replay. No full-library formal gate is claimed.
