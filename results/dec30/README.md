# Research files and verification receipts

[Guide](../../notes/2026-12-30-evidence/README.md) · [Check or search](../../experiments/dec30/README.md) · [Review limits](../../reviews/dec30/README.md) · [Checksums](SHA256SUMS)

## Where to recover a published file

The [inventory](files.tsv) lists 4,435 research files from five pinned revisions. The four additions are disjoint from one another and leave the main files unchanged. Each row gives the collection, path, mode, Git blob, byte length and SHA-256. Join the collection to [revisions.tsv](revisions.tsv) to get the commit.

| Source | Notes | Experiments | Results | Reviews | Research records | Formal files | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Main](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/2d6fe3160a8816a06a16f183d0a870122a509a89) | 365 | 253 | 50 | 209 | 183 | 617 | 1,677 |
| [December 27 archive](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/69a4fd35fd571ae16b818c00689f7bbe2d049fab) | 626 | 148 | 133 | 123 | 0 | 0 | 1,030 |
| [Constant inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/abc3ba860f815bdf83188b12b8b1b582d5745e5c) | 26 | 6 | 16 | 15 | 0 | 0 | 63 |
| [Complete histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/dde4abed7877944bdc96303978318f77dbe41b08) | 22 | 8 | 19 | 5 | 0 | 0 | 54 |
| [Shared readings and follow-ups](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/efa25a9dbd35148d6bd2c86a3118e4ebc53e8ed9) | 338 | 70 | 1,101 | 102 | 0 | 0 | 1,611 |

[Earlier versions](earlier.tsv) adds 1,432 further path and blob pairs found when comparing all seven public branch heads and 42 tags. The [reference table](refs.tsv) records those names, commits and tree IDs before this change. Its final column counts additional versions first encountered after the five collections above. The [tag list](tags.tsv) links to the commits. Files shared across branch heads count once at a given path and content. Changing the content gives a separate record.

This covers the six directories in the table at those heads and tags. Intermediate commits can hold other versions. The catalog points into Git history and does not copy files from another branch. It confers no integration or review status. Use [the file lookup](../../experiments/dec30/README.md) to find the stored version.

## Replays on 30 December

| Pinned source | Python | Lean | Receipt |
|---|---|---|---|
| `69a4fd3` | Ten output matches and the expected original decoder failure | Three strict stdin runs with matching output hashes | [December 27 archive](dec27.txt) |
| `abc3ba8` | Four output matches | Seven accepted inputs and one expected failed rewrite | [Constant inputs](constants.txt) |

**Twenty-four positive controls matched and two known failures reproduced.** The first verifier also checked 1,483 records in 1,023 evidence files. The second checked 53 records, including two reconstructed inputs and both duplicated outputs. These were selected controls under the published assumptions. The comparison used Python 3.12.5, Lean 4.33.1 on arm64 macOS and the existing built library. It did not rebuild the whole formal library or rerun every historical search.

## What the public handoff hashes establish

In the [125 later studies](../../notes/2026-12-30-evidence/release-checks.tsv), 124 handoffs reported one or more SHA-256 values. The local comparison matched all 107 original manifests and 21 directly identified files and verified 2,451 entries within the manifests. Files and dependencies can recur. The last column counts entries in a manifest, with zero for a direct file or the [stopped study](../../notes/2026-12-30-evidence/handoffs/8223674118.md).

The archive reader can verify that the listed digests occur in the corresponding public posts. The local comparison required source material outside the public archive. A public digest alone cannot reconstruct that material or prove the claim. The receipts above use previously published files and can be checked separately.
