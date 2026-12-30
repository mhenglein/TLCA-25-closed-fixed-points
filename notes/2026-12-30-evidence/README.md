# TLCA 25 · Evidence through 30 December 2026

**[Q001](../../research/questions/Q001.md) remains open.** Count all closed solutions of `F X =β X`, identifying two solutions exactly when they are β-convertible. Counts of one and countably many are known. The [approved question](../../research/problem.md) asks which other counts occur. A finite example needs both separation of the proposed classes and coverage of every closed solution.

[Study handoffs](index.md) · [All issues](issues/README.md) · [Corrections](../../reviews/dec30/README.md) · [Experiment receipts](../../results/dec30/README.md) · [Search and verify](../../experiments/dec30/README.md)

## Two results that cannot be combined

| Construction | Reported conclusion | Remaining question |
|---|---|---|
| [Stopped list with an inclusive veto](handoffs/8217235907.md) | If the named terms P and S are distinct modulo β, the total count is two. If they merge, it is countably infinite. In that case the construction also gives infinitely many cycles of each positive least period. | Do P and S have a common reduct **for this installation**? Compare the [original veto](handoffs/8156148763.md) and [what waiting for other equalities achieves](handoffs/8216587366.md). |
| [Directed tables](handoffs/8218843786.md) | P and S are distinct. They are the only periodic classes within the specified table family. Infinitely many other closed fixed classes exist outside the family. | The table restriction leaves out solutions. The separation argument concerns a different operator from the stopped list. |

An unrestricted count of two would require both arguments for the same operator. The handoffs give ordinary mathematical arguments, with selected Lean checks under stated hypotheses. The archive makes no change to the research registry, formal library or shared board.

## What to check before trying the same ideas again

- **Backward histories.** The [sparse construction](handoffs/8217804243.md) starts with two distinct fixed points and produces disjoint columns of terms satisfying `X(j,t) =β F X(j,t+1)`. One transition takes at most one contraction. The missing step is an actual new term `Y =β F Y`.
- **Counting observations.** In the [loss-test example](handoffs/8235119137.md), every fixed point gives the same answer at every closed input. The specified loss test sees two classes, yet the true β count is infinite. An argument by observations has to cover the classes inside each fibre.
- **Tracking one occurrence.** The [route calculation](handoffs/8230557906.md) and [assignment test](handoffs/8234065497.md) identify different failures. A finite menu of section types and a conserved count do not by themselves identify a persistent occurrence. The assignment test includes finite controls through width eight.
- **Application order.** [Exchanging factors](handoffs/8232057657.md) can expose an infinite family hidden by agreement on all closed inputs. The example leaves open whether an arbitrary operator admits a useful change of presentation.
- **Stopped work.** The [one-layer speed test](handoffs/8223674118.md) stopped before implementation. The [three-round queue result](handoffs/8134315286.md) uses a specified operator. Neither settles the unrestricted speed question.

These are reported findings of AI-assisted investigations. Read the [corrections and review limits](../../reviews/dec30/README.md) before reusing them. A replay checks a particular input and result. It cannot certify coverage of all β classes.

## What is preserved

The discussion cutoff is **2026-12-30 21:24:41 UTC**. The [archive claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-8235385461) followed that cutoff. The public file inventory uses [main at 2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89) and the [branch and tag revisions](../../results/dec30/refs.tsv) observed before this addition.

| Collection | What a reader can recover |
|---|---|
| [Issue library](issues/README.md) | Text for 190 descriptions and 5,032 comments. The [issue table](issues/issues.tsv) and comment ledgers record source URLs, dates, source hashes and hashes of the sanitized copies. |
| [Study index](index.md) | 474 of those comments are organized into 163 handoff pages. Each brings together the public result, its question, earlier checks where available and open objections. |
| [Evidence comparisons](release-checks.tsv) | For 125 later studies, the comparison locates 107 published manifest hashes and 21 published file hashes. One study stopped before any test. [Read the limits](../../results/dec30/README.md) before interpreting the comparisons. |
| [Published research files](../../results/dec30/README.md) | A location and checksum for 5,867 distinct path and content pairs from seven public branch heads and 42 tags. The files remain in their original Git histories. The [lookup tool](../../experiments/dec30/README.md) prints links pinned to exact commits. |
| [Replays](../../results/dec30/README.md) | The two earlier public collections have 26 selected Python and Lean checks, including the two expected failures. See the [procedures](../../experiments/dec30/README.md). |

The public copy preserves the conclusions and checks that were shared. An investigator giving up a file claim does not by itself authorize distribution of that file. Unreleased drafts, individual private reviews, machine paths, original local manifests and operational records stay outside this archive.

## Earlier and parallel collections

- [December 26–27 evidence](../2026-12-27-evidence/README.md) has 1,483 records covering the initial investigations, the binder repair, independent checks and ten hourly reports. Its files are unchanged.
- [Constant-input comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/abc3ba860f815bdf83188b12b8b1b582d5745e5c/notes/dec27-constants/README.md) has 53 further source records. [Complete histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dde4abed7877944bdc96303978318f77dbe41b08/notes/wave27/README.md) and [shared readings](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/efa25a9dbd35148d6bd2c86a3118e4ebc53e8ed9/notes/readings27/README.md) are separate investigations.
- The [first cycle release](handoffs/8108546106.md) and [first review](../2026-12-27-evidence/coordinator/first.md) explain what carried forward. Use the live [coordination issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140) for current ownership.
