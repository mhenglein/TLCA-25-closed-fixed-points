# TLCA 25 · Research checkpoint

14 December 2026 · [Research issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138) · [Earlier snapshot](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/13fdecc6d3a45ad191de5598cd323c70e4369ca5)

This is an archive of work on the earlier [baseline](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/8e2ba1453c799c043d7fdcf5c40db0000e1e5531). [Current main](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/0bce7ac0a34582fe79228dca6294636984e4a061) supersedes this branch for active research. The original issue was parked during the transition to exploration mode. Follow the current STATE.md and global-route issues. Keep the freeze on new Lean files and LaTeX work. Do not merge this snapshot.

## Verification and limits

A147 constrains periodic images. The isolated combined A147 tree passed 8,430 audited declarations and fresh aggregate replay. A149 and the partial exceptional-row files have separate scope and are provisional. The full count remains open.

This snapshot includes work through `c82c27b72bd52f196c1497dc8082ee208771963b` with 9 additional selected working files. Integration checks covered file integrity and scope. The full provisional tree has not been certified.

## Next test

Test whether the exceptional-row examples block a uniform third-class argument. Require a construction from two arbitrary fixed classes or a proof that a finite candidate has no additional classes.

Recheck ownership and the current default branch before resuming. Preserve later changes and keep source claims distinct from checked results.

## Files changed from the baseline

- `STATE.md`
- `formal/AxiomAudit.lean`
- `formal/FrontierResearch/CongruenceFeedback/Alarm.lean`
- `formal/FrontierResearch/CongruenceFeedback/Certificate.lean`
- `formal/FrontierResearch/CongruenceFeedback/Diagonal.lean`
- `formal/FrontierResearch/CongruenceFeedback/Guard.lean`
- `formal/FrontierResearch/CongruenceFeedback/Kernel.lean`
- `formal/FrontierResearch/CongruenceFeedback/Partition.lean`
- `formal/FrontierResearch/CongruenceFeedback/Printer.lean`
- `formal/FrontierResearch/CongruenceFeedback/Readers.lean`
- `formal/FrontierResearch/CongruenceFeedback/Rows.lean`
- `formal/FrontierResearch/CongruenceFeedback/Strict.lean`
- `formal/FrontierResearch/CongruenceFeedback/Systems.lean`
- `formal/FrontierResearch/CongruenceFeedback/Universal.lean`
- `formal/FrontierResearch/CongruenceFeedback/Variable.lean`
- `formal/FrontierResearch/ExceptionalRow/Avoid.lean`
- `formal/FrontierResearch/ExceptionalRow/Count.lean`
- `formal/FrontierResearch/ExceptionalRow/Filter.lean`
- `formal/FrontierResearch/ExceptionalRow/Gate.lean`
- `formal/FrontierResearch/ExceptionalRow/Mask.lean`
- `formal/FrontierResearch/ExceptionalRow/Normalize.lean`
- `formal/FrontierResearch/ExceptionalRow/Signal.lean`
- `formal/FrontierResearch/ExceptionalRow/Test.lean`
- `formal/FrontierResearch/ExceptionalRow/Unique.lean`
- `formal/FrontierResearch/ReverseEdge/Answers.lean`
- `formal/FrontierResearch/ReverseEdge/Barrier.lean`
- `formal/FrontierResearch/ReverseEdge/Count.lean`
- `formal/FrontierResearch/ReverseEdge/Descent.lean`
- `formal/FrontierResearch/ReverseEdge/Escape.lean`
- `formal/FrontierResearch/ReverseEdge/Exclusion.lean`
- `formal/FrontierResearch/ReverseEdge/Links.lean`
- `formal/FrontierResearch/ReverseEdge/Listings.lean`
- `formal/FrontierResearch/ReverseEdge/Observers.lean`
- `formal/FrontierResearch/ReverseEdge/Powers.lean`
- `formal/FrontierResearch/ReverseEdge/Programs.lean`
- `formal/FrontierResearch/ReverseEdge/Reports.lean`
- `formal/FrontierResearch/ReverseEdge/Search.lean`
- `formal/FrontierResearch/ReverseEdge/Signed.lean`
- `formal/FrontierResearch/ReverseEdge/Sparse.lean`
- `formal/FrontierResearch/ReverseEdge/Trees.lean`
- `formal/FrontierResearch/ReverseEdge/Twice.lean`
- `formal/FrontierResearch/ReverseEdge/Width.lean`
- `formal/audit.json`
- `notes/congruence-feedback.md`
- `notes/reverse-edge.md`
- `research/INDEX.md`
- `research/PLAN.md`
- `research/approaches/A147.md`
- `research/approaches/A149.md`
- `research/registry.json`
- `reviews/A147.md`
- `reviews/A149.md`
