# TLCA 25 · Evidence from 26–27 December 2026

**[Q001](../../research/questions/Q001.md) remains open.** Can a closed term have finitely many closed fixed points, with at least two distinct classes modulo β? The [approved problem](../../research/problem.md) asks for all possible counts. A finite example still needs both separation and a proof that every closed solution has been counted.

[Files by investigation](index.md) · [36 GitHub handoffs](handoffs.md) · [Machine-readable catalog](catalog.tsv) · [Run the checks](../../experiments/dec27/README.md) · [Earlier comparison](../resolution/integration/dec26.md)

## Where the arguments diverge

The quickest comparison is between **two preimages** and **two fixed points**. In the [modified single-list construction](coordinator/no-delay/report.md), both J₀ and J₁ map to J₀. Only J₀ is fixed among those two. The [handoff](coordinator/drDone.md) describes the nonperiodic components and explicitly leaves open whether J₀ equals b(K) or P. Read the [exclusion review](coordinator/no-delay-total/report.md) and [tag review](coordinator/no-delay-tags/report.md) alongside it. A classification of the nonperiodic part leaves the fixed points among the cycles to be determined.

| Question | What the evidence supports | What a new attempt must address |
|---|---|---|
| Can a smaller system produce another full solution? | In the [minimal multirow case](coordinator/s26A.md), the proper sections select the same full tuple. A subsystem can have infinitely many solutions when the other coordinates are frozen. | Show why other solutions satisfy the omitted equations. Compare the [failed lifts](coordinator/sw2A.md) and [cuts](swarm/LA/2026-12-26-cuts.md). |
| Did the candidate fail because of the mathematics or its implementation? | The [v1 host](../../experiments/dec27/swarm/LB/candidate.md) captured a binder. Read the [erratum](../../experiments/dec27/swarm/LB/ERRATUM.md) before using [v2](../../experiments/dec27/swarm/LB/candidate-v2.md). The schedule was unchanged. | Discard v1 as literal evidence. The [v2 row law](coordinator/s26B.md) still assumes the deliveries and needs P and b(K) to be distinct. |
| Does the nine-round comparison pass the actual trial? | [The proposed 9/20 record](coordinator/s26B.md) fails the gate at the actual positive index. [Independent replay](coordinator/sw2B.md) checks the selected lineage. | Test the index used by the installed construction. A witness for a different threshold cannot certify a switch here. |
| Can a chain of surviving copies be counted globally? | A [common path](coordinator/swRotationDone.md) can miss every common address. [Chronology](hourly/20261227-0624/central/chronology.md) and [component geometry](hourly/20261227-0728/central/component.md) constrain one occurrence. | Follow the same occurrence through the relevant projections. Compare [what survives activation](hourly/20261227-0828/central/activation.md) with the [stress test](hourly/20261227-0828/central/stress.md). Arbitrarily many markers can appear at the wrong address. |
| Can the construction block a problematic input? | [Tying the key to the input](coordinator/swB4done.md) yields infinitely many classes under the stated assumptions on the modified construction. A [protected comparison](coordinator/pkDone.md) can admit infinitely many off-key solutions. | Retest coverage at every relevant key after each change. See the [tester-key qualification](coordinator/hpkDone.md). These examples use different rules. |
| Does an endless computation give a fixed point? | The [guarded history](coordinator/s26X.md) advances at every stage while its avoidance property excludes the needed equality. A [persistent call](hourly/20261227-0728/public149.md) can coexist with uniqueness. | Prove equality of the initial state with its image in finite λβ. Compare the [escape investigation](swarm/LX/2026-12-26-escape.md). |

A concrete next test for the marked comparison is to try to realize the [stress construction](hourly/20261227-0828/central/stress.md) **at the required address inside the same activated payload** while satisfying the actual gate. The [cost estimate](hourly/20261227-0828/central/cost.md) is a lower bound. To turn it into a contradiction one needs an incompatible upper bound for that same lineage under the same assumptions. Read the [dispatch objection](../../reviews/dec27/hourly/20261227-0828/dispatchaudit/report.md), [repair](hourly/20261227-0828/central/induction.md) and [remaining origin assumption](../../reviews/dec27/hourly/20261227-0828/traceaudit/followup.md) first. Even a successful local test would leave the global counting obligations.

## Hourly reports

Each entry opens the dated handoff, including tests and dependencies. Times are UTC. The [coordinator reports](handoffs.md) overlap these rounds.

| Start | Main question or change |
|---|---|
| [26 Dec 23:16](hourly/20261226-2316/handoff.md) | Ordered paths in one fixed trial and the limits of section lifting |
| [27 Dec 00:17](hourly/20261227-0017/handoff.md) | Simultaneous fork demands and a closed 19-step control |
| [01:21](hourly/20261227-0121/handoff.md) | A visible witness and the height of two readings |
| [02:20](hourly/20261227-0220/handoff.md) | Distinguishing old starts under copying |
| [03:24](hourly/20261227-0324/handoff.md) | The finite route graph and the nine-round test |
| [04:23](hourly/20261227-0423/handoff.md) | Delayed work and what crosses an interface |
| [05:24](hourly/20261227-0524/handoff.md) | Arity, a single corner and the [corrections](hourly/20261227-0524/central/corrections.md) |
| [06:24](hourly/20261227-0624/handoff.md) | Sharing a substitution along one surviving occurrence |
| [07:28](hourly/20261227-0728/handoff.md) | Locating one branch inside a payload or index |
| [08:28](hourly/20261227-0828/handoff.md) | Excluding the index under the stated assumptions and testing the resulting cost bound |

## Scope and provenance

This is a snapshot of released work through **27 December 2026 at 12:09:55 UTC**, assembled against [2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89) under the [archive claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-8120180974). Some earlier experiments used [779e976](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/779e9762f19ac47d5ebc4315a6453ad8c396325a). The historical reports retain their original hypotheses, confidence, corrections and statements about what was local at the time. AI-assisted reviews document checks and disagreements. No claim status in the [research registry](../../research/INDEX.md) changes here.

The [catalog](catalog.tsv) contains 1,483 records in 1,023 evidence files across 172 source folders. It covers the initial and direct investigations, coordinator studies, ten hourly rounds and selected related reviews and studies. The snapshot excludes active or unreleased work, private coordination records, local infrastructure, duplicated setup material and third-party source texts. Some historical references to those files remain as plain text. A superseded or interrupted run is evidence of an attempt. A bounded search without a witness is inconclusive.

- Group by the parent of `source` to pair a report with scripts and attempts from the same investigation. The prefix identifies the collection. Separate repetitions may share a digest.
- `path` is relative to the repository root. Add `#` and `fragment` when present to navigate to an individual log. `issue` links the 36 coordinator handoffs matched to posted text before adaptation.
- `source_sha256` identifies the original input. `archive_sha256` identifies the checked-in file. A group of observations shares the latter hash. Use the original hash to compare independent reruns.
- `exact` preserves bytes. `adapted` covers adjusted links, formatting and removal of local details. `portable` marks scripts adjusted for the archived layout or formatting. `recorded` groups outputs with local paths removed. `fenced` wraps a recoverable Lean input.
- The 467 text records include notes, reviews and three constructor documents. The other records comprise 141 Python scripts, 15 data files, 579 outputs and 281 Lean inputs. File counts include repeated checks and revisions. They do not measure independent confirmations.

## Lean inputs

The [Lean collection](lean) preserves historical stdin inputs, including drafts, partial tests and failures. Extract an individual input with the [replay instructions](../../experiments/dec27/README.md). The verifier checks the original bytes of every input. Three inputs were rechecked with Lean for this archive. See [the replay receipt](../../results/dec27/replay.txt) for the exact selection. Local lemmas about reductions, finite tables or tags leave their installation and coverage assumptions to the ordinary arguments. The repository’s formal library is unchanged.
