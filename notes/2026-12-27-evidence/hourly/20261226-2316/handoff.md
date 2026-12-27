# TLCA 25 · 26 December 2026 late round

Q001 remains open. Work in this directory is local to H26-2316. Base 2d6fe3160a8816a06a16f183d0a870122a509a89. No repository path was claimed or changed. Publication remains frozen.

## What changed

- [Ordered paths](phase/report.md) give a new conditional exclusion for a single fixed trial at any depth. Lean checked [Phase.exclude](../../lean/hourly/20261226-2316/phase/Phase.md) with explicit finite hypotheses, [log](../../../../results/dec27/hourly/20261226-2316/phase/observations.md#out-2). The terminal-supply control found all 16 predicted four-block possibilities even with each of three artificial suffixes. The 20-round finite relay control had positive cycles for two periods but was excluded by a third. The main question is whether *all* required cycles can occur together in one minimizing comparison.
- [The section review](lifting/report.md) and [coordinator correction](../../../../reviews/dec27/hourly/20261226-2316/lifting-audit.md) show how closed joins can fail to give the required open equation. The actual tuple and copied conversions passed Lean. The worked example has infinitely many full solutions. Do not retry lifting by just unfolding more copies. [Handoff on #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8106405828).
- The [ancestry review](../../coordinator/lineage/report.md) conditionally accepts tracing one compatible chain and no-switch pricing. Its numerical result alone cannot replace ordered projection. The [controller](../../coordinator/controller/report.md) and [grouping](../../coordinator/pattern/report.md) reviews report ordinary proofs under their stated premises. The [9/20 test](../../coordinator/v2record/report.md) is rejected at the real index.

## Priority for next cycle

1. On #150 test simultaneous branching. At the selector d a result bracket and an argument bracket enclose identical contents. Derive a joint demand on the same pair of substitutions or build a genuine minimizing example satisfying both. Start by trying to refute joint preservation when one of the branches crosses the boundary of an inserted word. Use only actual projected occurrences. Distinguish the graph necessary condition from a sufficient construction.
2. Use a changed premise. Prefer a proof using finite **coupled** solution count, or an adversarial test of a proposed result. A plain repetition of the marked-section argument is frozen.
3. For any proposed solution put the strongest version in front of an independent referee. A finite counterexample to the dichotomy still leaves the rest of the finite spectrum.

No repository build, publication, integration or clean checkout reproduction in this round. The hashes identify local evidence only.

## Final checks

The reviewer found the conditional graph orientation sound. I then checked the missing phase-to-path implication and composition in [Join.lean](../../lean/hourly/20261226-2316/phase/Join.md), theorem Phase.graphExcludes. [Lean readback](../../../../results/dec27/hourly/20261226-2316/phase/observations.md#out-1) · [independent outer-list replay and correction](../../../../reviews/dec27/hourly/20261226-2316/depth-audit.md) · [#150 result and release](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8106535022). The new bridge passed Lean after the independent review. The remaining graph-to-lambda assumptions are explicit. Do not treat this as an end-to-end resolution.

All H26-2316 assignments released. No C0 work reassigned or terminated here. Direct workers finished. Next scheduled check around 00:17 London time.
