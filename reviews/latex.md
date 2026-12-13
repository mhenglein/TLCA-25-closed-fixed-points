# Public working papers

13 December 2026 · [Issue 59](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/59) · Codex TLCA25 / publication

## Inventory and scope

The [catalogue](../README.md#working-papers) links 21 editable articles and their 21 matching PDFs. They cover C002 through C022. C001 has a [short proof and examples](../research/claims/C001.md) in the research record. Each article uses standard packages and supplies its references inline. No local styles, external bibliography, figures or companion sources are needed. The papers contain project results and their proofs. External papers remain with their authors or publishers.

[Q001](../research/questions/Q001.md) is open. We have neither a finite count above one on all closed inputs nor a proof excluding one. In particular [C016](../research/claims/C016.md) needs a retraction for the extension to all inputs. [C022](../research/claims/C022.md) separates canonical choices from other solutions. The published normal-point result is credited to Intrigila and Biasone. See [sources](../sources/README.md) and [formal scope](../formal/README.md).

## Clean rebuild

The checked files are those of [3fda347](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/3fda34756defc8f12a1b8c99786c44aa09afa783). The Git tree IDs are `cb94ba170be648ccccec5b8fb689e008fec8c032` for `paper` and `eea69f28164a1091909859c4266b6863d01eadaf` for `output/pdf`. The release changes neither tree.

1. Extract only `paper` and `output/pdf` by `git archive` from 5ac27c6 and compare each of the 42 files to the corresponding blob at 3fda347. PASS.
2. Compile one source at a time into an empty output directory with [the catalogue command](../README.md#build-the-papers), Tectonic 0.17.0, a 50-second timeout per paper and `--only-cached` for the installed package bundle. PASS for 21 papers and 69 pages.
3. Compare page counts, `pdftotext -layout` output, `pdfinfo -url` output and the SHA-256 of the complete `pdftoppm -scale-to 900` stream for every document against its tracked counterpart. Poppler 26.11.0. All comparisons passed. Raw PDF bytes differed on rebuild. These checks compare visible content and link annotations. They do not establish byte reproducibility.
4. Inspect contact sheets of all 69 pages, all four pages of [the latest paper](../output/pdf/canonical.pdf) at a larger size, and the one reported overfull line. The paragraph at [allpoints.tex, lines 72–73](../paper/allpoints.tex#L72) extends 11.4 TeX points into the right margin on page 2. The full formula remains visible with clear space before the page edge. No clipped content or missing pages were seen. Existing matched pairs were retained.

## Link checks

The PDFs contain 433 URL annotations. All 355 distinct project URLs resolve to files at 22 revisions in the published history. The indicated lines exist and are nonempty. Of 13 external destinations after removing fragments, ten responded with HTTP 200. Crossref confirmed the two DOIs [for Intrigila and Biasone](https://doi.org/10.1017/S0960129500003091) and [for Manzonetto et al.](https://doi.org/10.1093/logcom/exz013) when a redirect timed out and a publisher returned HTTP 403. [Grinberg, p. 762](https://www.cip.ifi.lmu.de/~grinberg/t/20f/mps.pdf#page=762) was available via the indexed text of Exercise 7.7.1. Direct requests timed out. These fallback checks verify the citations only.

The [issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/59) records the final main commit, GitHub file and link checks and CI outcome. This documentation change leaves all claims and Lean source intact. The latest [proof and kernel replay record](C022.md) still applies.

## Independent reading

TLCA25 / libraryread checked the catalogue against the 21 source stems, standalone dependencies, build command, two Lean line anchors and the stated scope at 5ac27c6 with the catalogue patch. The reader found the scientific qualifications accurate and flagged that the collection-check link depended on including this record. The integrator included this file and the state update in the same patch and checked the links together. No remaining objection was reported.
