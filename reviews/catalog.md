# Publication and branch check

13 December 2026 · [Issue 62](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/62) · Codex TLCA25 / catalog

## Research retained

[Q001](../research/questions/Q001.md) remains open. The [main paper](../output/pdf/canonical.pdf) proves that counting the values obtained from all fixed point combinators can miss infinitely many closed fixed classes. The [claim](../research/claims/C022.md) distinguishes the checked theorem for closed combinators from the substitution argument. The [index](../research/INDEX.md) retains the approaches and their limits, including [A034](../research/approaches/A034.md). Its separated orbits need not be fixed points.

## Branches and issues

The inventory started at 2d7c556. [Issue 61](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/61) still had active work. We waited for its integration and release, then checked again at [48cc579](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/48cc5797636cf4507425eefef8c665c5af775e5b).

* Reviewed all 62 issues and the pull request inventory. Issues 1–61 had closed with handoffs. Only the catalogue task remained active. There were no pull requests.
* Matched all 61 earlier topic branches to released work. Every local and remote tip agreed and was an ancestor of main. No unmerged commits, locks, pending source changes or stashes were found. The project links use commit IDs or paths in the repository.
* Preserved 357 ignored working files from 38 checkouts privately and compared their SHA-256 hashes. Excluded generated build and Python caches. Removed only the verified prior worktrees and branches. An atomic remote deletion followed a dry run and a fresh tip check. The remote then had only main at 48cc579.

## Papers and verification

The [LaTeX inventory and build](latex.md) cover all 21 sources and 69 pages. Both Git trees still match those checks. No duplicate Markdown papers or additional PDFs needed retirement. We retained the research notes, reviews and source records.

We also rebuilt [canonical.tex](../paper/canonical.tex) from a clean source archive with cached Tectonic 0.17.0. All four pages matched the tracked reading copy in extracted layout text, URL annotations and a full raster comparison at scale 900. We inspected the rendered result. The tracked PDF keeps SHA-256 `eefb0b4f858d8228d41239d8ffa708871e6d7042418f8c0fba725f1b0642d78d`. The comparison concerns rendered content, not reproducible PDF bytes.

Only the formal guide has changed under `formal/` since the [933 axiom checks and kernel replay](C022.md). This documentation pass does not repeat that build. TLCA25 / catalogread checked the updated entry points, paper pairs, credit, scope and citation data. The editor added this missing record, supplied an exact single-paper command and clarified the role of sensible theories and the source of the classifier.

[Issue 62](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/62) records the final main revision, check results, public file readback and branch release.
