# Replay the early label and open test argument

29 December 2026 · [Proof](relay.md) · [Limits](relay-limits.md) · [Review](../../reviews/moves28/relay.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `efa129560d7e5ea663e4bb4ce69ce80374a12f2e`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/relaychecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/relaychecks.py --extract Relay9 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/relaychecks.py) reconstructs [Cascade7](Cascade7.md) as in [its replay](display-replay.md). It appends [Relay9](Relay9.md) with one blank line. The [manifest](../../results/moves28/relay/checksums.tsv) records hashes of all nine inputs and transcripts. The [other inputs](../../results/moves28/relay/trials.json) are zero-based, half-open line edits against a named parent. Apply changes in reverse order.

Relay1 and Relay6 need qualification of box and run respectively. Relay8 uses incorrect named parameters for a β step. The three diagnostics are retained. The other six inputs are positive. Relay2 checks a single prefix. Relay3 handles any finite list and the arbitrary missing label. Relay4 distinguishes genuine and weak endpoints. Relay5 orders the two paths. Relay7 produces the open decomposition. Relay9 verifies the converse. The [review archives](../../results/moves28/relay) preserve normalized source and transcript lines including separate controls. For the supplementary peak control, append its source to the reconstructed Cascade7 before running strict stdin. It is outside the main nine inputs.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
