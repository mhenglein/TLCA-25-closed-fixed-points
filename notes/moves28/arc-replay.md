# Replay the anchor family and the size counterexample

29 December 2026 · [Proof](arc.md) · [Limits](arc-limits.md) · [Review](../../reviews/moves28/arc.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `67976d0123f68555abb10ce5b0f63fa2e5a19053`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/arcchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/arcchecks.py --extract Gap2 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/arcchecks.py) builds the full [Twin21](Twin21.md) input as in [its replay](twin-replay.md), then attaches [Gap2](Gap2.md) with one blank line. The [manifest](../../results/moves28/arc/checksums.tsv) records hashes of all inputs and outputs. The [other inputs](../../results/moves28/arc/trials.json) are zero-based, half-open line edits against a named parent. Apply the changes in reverse order. A JSON string in place of a text transcript preserves exact whitespace.

There are 32 strict transcript comparisons with 17 compilations and kernel replays. The other 15 inputs must fail with exactly the recorded diagnostics. A failed trial is never a negative theorem.

* Skew1–3 cover the two reductions and the cost of the endpoint. Arc1–8 add arbitrary labels, strict comparison and the uniform supplier. Arc2 mishandled an induction hypothesis. Arc7 had a name collision between two different boxes. Arc8 is the conditional proof reviewed before integrating the size argument. Gap1 needed reassociation of an addition in a monotonicity bound. Gap2 includes the short arithmetic argument and both final theorems.
* [Fan working files](../../results/moves28/arc/PriceFan-archive.json) retain the original appends, reports and handoff. The handoff's generic prefix description needs this correction. Begin each with the bytes of Fresh12, including its terminating newline. Concatenate the append directly. For Fan12–14 put append 4 before the named append. For Fan17–19 put append 4 then 14 before the named append. The first 18 transcripts matched the original logs exactly in the integrator's replay.
* Fan1–4 test the shapes of the possible reductions. Fan5–16 develop independent polynomial size estimates, with failed tactic and arithmetic versions preserved. Fan17–18 were missing definitions or notation. The worker stopped before running Fan19. The integrator ran it successfully. Its `peak19` proves the same large-join statement using 100(k+1) and expanded polynomial estimates. Gap2 instead uses 10k+1 and a bound in terms of the size of M. These calculations share the fan shape argument.
* The remaining four [archives](../../results/moves28/arc) retain the independent readings, including restrictions that were not carried into the conclusions. Files are stored as hashed lines with private paths normalized.

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
