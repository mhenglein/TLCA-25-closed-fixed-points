# Read and verify the December 30 archive

[Reader’s guide](../../notes/2026-12-30-evidence/README.md) · [Discussions](../../notes/2026-12-30-evidence/issues/README.md) · [Receipts](../../results/dec30/README.md)

Run these commands from the root of the evidence checkout with Python 3.12. The reader uses the standard library. The default check is offline and executes no archived experiment. The optional Git check reads the local object database.

## Find a result

```sh
python3.12 -IB experiments/dec30/verify.py --find "stopped veto"
python3.12 -IB experiments/dec30/verify.py --comment 8217235907
python3.12 -IB experiments/dec30/verify.py --file "open-transport.md"
python3.12 -IB experiments/dec30/verify.py --issue 150 | less
```

`--find` matches case-insensitive phrases in the title or text after collapsing whitespace. `--issue` restores the discussion in chronological order, including comments stored on the handoff pages. `--file` returns the SHA-256 and a GitHub URL for each matching public file version. A partial path can return several revisions. The reader prints verification messages on standard error so that standard output contains only the requested material.

## Check the archive

```sh
python3.12 -IB experiments/dec30/verify.py
shasum -a 256 -c results/dec30/SHA256SUMS
```

The first command checks the four archive directories, detects unexpected files, locates each issue body and comment, recomputes the archived text hashes, checks ordering and membership, and reconciles the study digests with their public handoffs. It checks the structure of the Git file inventory. The second command independently checks the listed bytes. The checksum list excludes itself and bytecode caches.

For a second check of the public Git objects, use a full checkout containing the [listed revisions](../../results/dec30/refs.tsv), including the other branches and tags. A shallow or single-branch clone may lack them. In a separate full clone of the original repository, the normal remote branch and tag fetches supply these objects while the references are available.

```sh
python3.12 -IB experiments/dec30/verify.py --git
```

This adds a comparison of the recorded tree IDs, file paths, Git blob IDs, sizes and SHA-256 values across the six research directories. Source revisions are fixed in the tables. The command reports a missing object as an error. It makes no fetch and writes no files.

## Recheck the public experiments

The [December 27 instructions](../dec27/README.md) include all eleven Python cases and the three selected Lean invocations. Compare their outputs with the [new receipt](../../results/dec30/dec27.txt). Use a disposable checkout with a built formal library for Lean. Both collections use formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`, Lean 4.33.1 and Python 3.12.5.

```sh
python3.12 -IB experiments/dec27/verify.py --controls
```

For the second collection, use a **separate checkout** at [abc3ba8](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/abc3ba860f815bdf83188b12b8b1b582d5745e5c). Follow its [library instructions](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/abc3ba860f815bdf83188b12b8b1b582d5745e5c/notes/dec27-constants/README.md), then run the following command at that checkout’s root.

```sh
python3.12 -IB experiments/dec27-constants/verify.py --lean
```

The [second receipt](../../results/dec30/constants.txt) identifies all four Python runs and eight Lean attempts. Each verifier checks the specific expected failure. A different failure does not count as a match.

The [registered experiment suite](../manifest.json) is separate. Run `python3.12 -B scripts/reproduce.py --output "$output"` from a clean committed checkout with `output` set to a new directory outside the repository. Diagnostic searches can remain inconclusive even when the procedure finishes successfully.
