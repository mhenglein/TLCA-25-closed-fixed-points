# Replaying the 26–27 December evidence

[Reader’s guide](../../notes/2026-12-27-evidence/README.md) · [Study index](../../notes/2026-12-27-evidence/index.md) · [Catalog](../../notes/2026-12-27-evidence/catalog.tsv) · [Recorded checks](../../results/dec27/replay.txt)

Run these commands from the repository root with Python 3.12. The verifier uses the standard library.

```sh
python3.12 -IB experiments/dec27/verify.py
python3.12 -IB experiments/dec27/verify.py --controls
```

The first command validates cataloged file digests, checks every output anchor, extracts and hashes all Lean inputs and parses the Python scripts without running them. The second runs the eleven fixed cases in [verify.py](verify.py), with a 180-second timeout per case. The first must reproduce the specific original decoder assertion. A different failure fails the check. The other ten require exit code zero and a byte-for-byte match to the original standard output hash.

Compare the [v1 failure](swarm/LB/check.py), [erratum](swarm/LB/ERRATUM.md), [v2 check](swarm/LB/check_v2.py) and [independent reconstruction](swarm/B3/recheck-v2.py). The two candidate documents each retain one line containing spaces because the controls pin the original bytes. They account for two whitespace warnings in the patch. The remaining cases exercise bounded reductions, copy histories, dispatch and pending indices. No case runs the entire candidate installation.

## Lean replay

Use the repository toolchain and a built library. The three selected inputs import `FrontierResearch` or `FrontierResearch.Directed.Budget`. If needed, build the imports first with `(cd formal && lake build FrontierResearch FrontierResearch.Directed.Budget)`. With Bash or zsh, run the following from the root.

```sh
set -eo pipefail
for source in hourly/20261227-0828/central/stdin.lean coordinator/no-delay/Single.lean coordinator/no-delay/Diagonal.lean
do
  python3.12 -IB experiments/dec27/verify.py --source "$source" |
    (cd formal && LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin)
done
```

For another input, supply its exact `source` from the catalog. The extractor checks the original SHA-256 before writing to stdout. Some historical inputs are intentional negative tests or depend on a particular checkout. Read the corresponding report first. See the [limits of the table argument](../../notes/2026-12-27-evidence/coordinator/no-delay/report.md) and [scope of the marked comparison](../../notes/2026-12-27-evidence/hourly/20261227-0828/handoff.md).

Other historical scripts can depend on specific working directories, generate sibling files or use expensive search limits. Inspect their reports and use a disposable checkout. The curated replay command is separate from the repository’s registered experiment suite.
