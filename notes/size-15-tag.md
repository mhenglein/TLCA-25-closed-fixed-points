# Size 15: TAG-N and the operator audit

24 December 2026 · [Issue #189](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/189) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/189#issuecomment-8013965575) · base 6af7df2 · [script](../experiments/small-census/size15tag.py) · [results](../results/size15-tag/)

**Status: not reviewed.** Q001 stays open. This note proves nothing new. It runs the first pass of the size-14 census of [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) at size 15 and records what it gives. The verdicts rest on results that are not reviewed here:

- Theorem TAG-N, Lemma T and Lemma F of [tag-need](tag-need.md);
- the NEED certificates of `need.py`;
- the simple tests of the operator audit ([reviews/operator-audit.md](../reviews/operator-audit.md)) and erasure;
- for the cross-check, the word-process verdicts of [size-15-words](size-15-words.md).

The census itself is a frozen draft, [3465b8f](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/3465b8f3682196b6e7b9d029f1dc70072b15882a), whose branch is gone. This note uses its scripts read-only and changes none of its records.

## Result

[#189](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/189) asks what TAG-N and the operator audit cost at size 15, what they leave, and whether they agree with the word-process verdicts of #188. Here is what they give.

- **Control (§2).** At size 14 the driver reproduces the census's first pass **byte for byte**: all 32 TAG-N shards, all 32 audit shards, the joined table and the table of flow refusals. So the runs at size 15 are that first pass, changed only in the size. The control reproduces the census, so it shows that the driver is faithful, not that the census's verdicts are right.
- **H1, cost: holds.** On a uniform sample of 20,000 terms, the two tests take 0.55 ms of CPU per term. That extrapolates to 0.36 core-hours for all 2,369,982 terms, against the bound of 50. The full pass, with its checks, then took 7.5 minutes on 4 workers, with 0.35 core-hours of tests (§4).
- **H2, coverage: holds.** The sample leaves 75 terms UNKNOWN, 0.38%. The Wilson 95% interval is 0.30% to 0.47%, below the bound of 1%. The full pass leaves **10,485 of the 2,369,982 normal terms UNKNOWN (0.44%)**, inside the interval of the sample.
- **H3, agreement: holds.** Among the 2,126 derived operators of #188, no operator gets one class from one test and infinitely many from another. The audit gives one class to none of the 1,446 that Lemma O settles. TAG-N certifies 1,442 of them on its own. The flow check refuses the other 4, the audit leaves them, and only the word route settles them (§5).
- **H4, the 35: holds.** TAG-N or the audit gives infinitely many classes to each of the 35 operators whose word process the runs find unbounded. TAG-N certifies the 28 with NEED, and the audit's simple tests give the other 7 INF. None is left.
- **The full pass (§4).** At size 15 the first pass gives 604,792 normal terms one class and 1,754,705 infinitely many, and it leaves 10,485. With the word route, 10,481 stay UNKNOWN.
- **Where a counterexample can be (§4).** By Lemma F and Theorem TAG-N, a term that the flow check passes has one class or infinitely many, whether or not the NEED search finds a proof. So among the normal terms of size 15, a counterexample to Q001 is one that the flow check refuses. The flow check refuses 2,196 terms. The audit leaves 1,297 of them, 1,055 with a NEED proof and 242 without, and Lemma O settles 4. So 1,293 normal terms of size 15 are the only places for a normal counterexample, conditionally on unreviewed results.

## 1. Method

The census's first pass gives each closed normal term of size 14 a verdict in two ways.

- **TAG-N.** `tag14.py` calls `paths14.describe` on each term, in the order of `census.normals`. That first runs the flow check of Lemma F ([tag-need §5](tag-need.md)) on D D p. If the flow check passes, it then runs a NEED search that merges paths of claims, and it replays each proof that it finds. A success certifies need and (ii⁺), so Theorem TAG-N gives infinitely many classes (INF). A refusal by the flow check or a failed NEED search decides nothing.
- **The audit.** `normal14.py` lists the terms again with the spine generator of [the operator audit](../experiments/operator-audit/check.py) and applies its simple tests ([reviews/operator-audit.md](../reviews/operator-audit.md)). A constant operator has one class (ONE). An operator headed by its first variable, or one that passes Guard.Safe or the argument test, has infinitely many (INF). An operator that passes none of these is tested for erasure through power four by `develop.py`. If Fᵏ p and Fᵏ I have a common reduct, then Fᵏ is constant and F has one class. Otherwise the audit gives UNKNOWN.

`normal14.py` joins the two tests by a prefix code of the term, never by row number, and stops at a conflict. `flow14.py` runs the NEED search on each term that the flow check refuses, to list which of them have need.

[size15tag.py](../experiments/small-census/size15tag.py) runs the same driver at size 15. The two files it needs from the draft, `paths14.py` and `develop.py`, are byte-identical copies in [census14/](../experiments/small-census/census14/). The script checks their SHA-256 against the draft's `sources.sha256`, and does the same for the ten modules that TAG-N and the audit load. Those modules are unchanged on this branch since 3465b8f. The driver's only change is one more digit, e, in the prefix code, for de Bruijn indices up to 14. Like the census, it runs with `PYTHONHASHSEED=0` and splits the terms into 32 shards by index modulo 32.

## 2. The control at size 14

The script runs the first pass on the 563,907 closed normal terms of size 14. It compares the SHA-256 of each of its tables with the census's, which are recorded in [census14-first-pass.sha256](../results/size15-tag/census14-first-pass.sha256): `tag-00.tsv` to `tag-31.tsv`, `audit-00.tsv` to `audit-31.tsv`, `normal.tsv` and `flow.tsv`. All 66 match. The census ran Python 3.12.5, and this run Python 3.13.13. So the control gives the census's table:

| TAG-N | Audit ONE | Audit INF | Audit UNKNOWN |
| --- | ---: | ---: | ---: |
| Yes | 0 | 389,386 | 9,838 |
| No certificate | 148,029 | 14,970 | 1,684 |

Together that is 148,029 ONE, 414,194 INF and 1,684 UNKNOWN. The flow check refuses 197 terms. 125 of them have a NEED proof: the audit gives 38 of these INF and leaves 87. The other 72 have no NEED proof: the audit gives 33 INF and 30 ONE, and leaves 9. The control takes 69 seconds on 4 workers, with 225 CPU-seconds for TAG-N and 17.5 for the audit.

**Mutants.** The control must fail when the driver is changed. Each of these changes is caught:

- erasure turned off, so the audit leaves the terms whose powers erase: tables differ;
- the flow check skipped, so TAG-N certifies the 125 refusals with a NEED proof: tables differ;
- the digits 0 and 1 swapped in the prefix code: tables differ.

Two more checks are also exercised:

- reading the audit's `safe` as one class stops the join with a conflict, at size 14 and on the derived operators of §5;
- a changed byte in the copy of `paths14.py` changes its SHA-256.

## 3. The sample at size 15 (H1, H2)

The sample takes 20,000 of the 2,369,982 closed normal terms of size 15, uniformly without replacement, with `random.Random(189)`. The SHA-256 of its sorted indices is `482c69dbe8bf54c3c19ad924cb8cbc7bdc4246f6ea879535b95ccbbaf55f5bf4`.

| TAG-N | Audit ONE | Audit INF | Audit UNKNOWN |
| --- | ---: | ---: | ---: |
| Yes | 0 | 13,836 | 417 |
| No certificate | 5,032 | 640 | 75 |

No term gets both verdicts. Together the two tests give 5,032 terms ONE (25.2%), 14,893 INF (74.5%) and 75 UNKNOWN (0.38%). The Wilson 95% interval for the fraction UNKNOWN is 0.30% to 0.47%. At size 14 the fraction was 0.30%. The flow check refuses 12 sample terms. 8 of them have a NEED proof: the audit gives 2 of these INF and leaves 6. Of the other 4, the audit gives 2 INF and 1 ONE, and leaves 1. [sample-unknown.tsv](../results/size15-tag/sample-unknown.tsv) lists the 75. The flow check passes 68 of them, which have no NEED proof, and refuses 7.

**Cost.** CPU time per term, measured with `time.process_time` around each test on an arm64 Mac:

- TAG-N: 0.50 ms on average;
- the audit: 0.047 ms on average;
- both: 0.55 ms on average, with a median of 0.27 ms, a 99th percentile of 4.3 ms and a maximum of 507 ms.

At 0.55 ms per term, all 2,369,982 terms take 0.36 core-hours. That is less than 1% of the bound of H1. Building the terms takes 1.2 seconds and 0.9 GB per process.

## 4. The full first pass at size 15

The cost is small, so the script also runs the whole first pass at size 15 (`--full DIR`). It writes the 64 shards, `normal.tsv` and `flow.tsv` to a directory outside Git, about 280 MB. It then checks that the sample's verdicts and those of the derived operators are the same in the full tables. The receipt is [full.json](../results/size15-tag/full.json). It holds:

- the counts, including the audit's reasons and the flow refusals that the audit leaves;
- the SHA-256 of `normal.tsv`, of `flow.tsv`, of the list of shard digests and of the UNKNOWN prefixes;
- the timings, which are not compared.

| TAG-N | Audit ONE | Audit INF | Audit UNKNOWN |
| --- | ---: | ---: | ---: |
| Yes | 0 | 1,625,850 | 49,578 |
| No certificate | 604,792 | 79,277 | 10,485 |

Together that is 604,792 ONE, 1,754,705 INF and 10,485 UNKNOWN (0.44%), with no conflict. The two generators give the same 2,369,982 prefix codes, since the join pairs every term once. TAG-N certifies 1,675,428 terms. As a check on the generators, the audit finds 563,907 constant operators. These are the terms λx.e with e closed and normal of size 14, and there are 563,907 such e.

The flow check refuses 2,196 terms:

| NEED proof | Audit ONE | Audit INF | Audit UNKNOWN |
| --- | ---: | ---: | ---: |
| Yes | 0 | 545 | 1,055 |
| No | 202 | 152 | 242 |

**Where a counterexample can be.** Take an operator with finitely many classes, at least two. By the corollary of [tag-need §4](tag-need.md), it has need. Also, for every closed normal e, some reduct of its D D p contains Ω (λz.e), so (ii⁺) fails. Lemma F is sound, so the flow check refuses such an operator.

Now take a term that the flow check passes. By Lemma F it satisfies (ii⁺). So by Theorem TAG-N it has infinitely many classes if it has need, and exactly one if it has not, whether or not the NEED search finds a proof. So the 9,188 UNKNOWN terms that pass the flow check are no counterexamples, even though their counts stay unknown.

Hence, among the normal terms of size 15, a counterexample is one of the 1,297 flow refusals that the audit leaves, provided the audit's verdicts are right. [full-flow.tsv](../results/size15-tag/full-flow.tsv) lists them, with their NEED status and the word route:

- 1,055 have a NEED proof, and Lemma O settles 4 of these;
- 242 have none.

At size 14 the same count was 96 (87 with a NEED proof and 9 without). The census settled all of them, by further tests and hand proofs that are not reviewed.

With its checks, the full pass took 7.5 minutes of wall time on 4 workers and 7.1 GB in the main process. Its tests took 0.32 core-hours for TAG-N and 0.026 for the audit, close to the sample's estimate of 0.36 for both.

## 5. The derived operators (H3, H4)

`size15words.py` lists the 2,126 derived operators of #188. The script checks that the listing's SHA-256 is that of [results/size15-words/summary.json](../results/size15-words/summary.json), `547a27089e3b…`. It then runs both tests, and the NEED search of `paths14.py`, on each of the 2,126.

| Word route | Operators | TAG-N | Audit ONE | Audit INF | Audit UNKNOWN | Left by both |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Lemma O (INF) | 1,446 | 1,442 | 0 | 1,246 | 200 | 4 |
| unbounded | 35 | 28 | 0 | 26 | 9 | 0 |
| no verdict | 645 | 0 | 295 | 296 | 54 | 54 |

- **No conflict.** No operator gets ONE from the audit and INF from TAG-N or from Lemma O. The 295 that the audit gives one class have no NEED proof, and the word route gives them no verdict. This cross-check is partly independent. TAG-N and the word route both rest on the NEED certificates of `need.py`, while the audit's ONE rests on erasure.
- **The 1,446.** TAG-N certifies 1,442. The flow check refuses the other four, which have a NEED proof and are left by the audit:
  - λx y z.y y (x (x (λu.z))) z;
  - λx y z.y (λu.y) (x (x z)) z;
  - λx y z.y (λu.y) (x (x z)) y;
  - λx y z.y (x (x (λu.z))) y z.

  These are exactly the kind of operator where §4 places a counterexample. Here Lemma O settles them, conditionally on the word-process proofs.
- **The 35.** TAG-N certifies the 28 with NEED, and the flow check refuses none of the 35. The audit gives INF to 26 of the 35, including all 7 without NEED. So each of the 35 has infinitely many classes, conditionally, and H4 holds.
- **NEED.** The original search of `need.py` and the path search of `paths14.py` agree on all 2,126: 1,474 with a proof and 652 without.

[derived-open.tsv](../results/size15-tag/derived-open.tsv) lists the 58 derived operators that both tests leave: the 4 above and 54 with no verdict.

## 6. Validation

`size15tag.py` prints 6 checks, each PASS or FAIL, and exits 1 if one fails. Its default run takes 150 seconds of wall time and 5.0 GB in the main process, with 4 workers for the control.

| Check | What it tests |
| --- | --- |
| `sources` | the SHA-256 of the two copies and the ten modules, against the draft's `sources.sha256` |
| `control` | the 66 tables of the census's first pass at size 14, byte for byte, and its counts |
| `sample` | the 20,000 terms of §3: no conflict, at most 50 core-hours extrapolated, a Wilson upper bound below 1% |
| `derived` | the listing SHA-256 of #188, no conflict, no ONE among the 1,446, and the 35 |
| `mutants` | the six changes of §2, each caught |
| `digest` | [summary.json](../results/size15-tag/summary.json), sample-unknown.tsv and derived-open.tsv against the run, except the timings |

`--full DIR` adds the check `full`. It compares the receipt with full.json and full-flow.tsv, and the sample and derived operators with the full tables.

The default run and `--full` were run from a clean clone of the commit that adds this note, together with the census's upstream controls of TAG-N (`tagneed.py`, `need.py`, `bindtime.py`, `witness.py`, `selfcall.py`, `selfvac.py` and `template.py`, each with and without `--mutations`) and `scripts/reproduce.py`. The results are recorded on [#189](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/189).

## 7. Failed and inconclusive attempts

- **The hash seed.** The census ran with `PYTHONHASHSEED=0`. The script restarts itself with that seed before any test, so its tables do not depend on the order in which Python iterates sets. No run without the seed was compared, so whether the tables need the seed was not tested.

## 8. Limits

- **A first pass only.** At size 14, the census settled its 1,684 UNKNOWN normal terms with further tests (`extra14.py`) and 54 hand proofs. None of that ran here. Terms of size 15 with a redex are not considered at all.
- **Bounded tests.** A failure is UNKNOWN, not a verdict:
  - the NEED search checks at most 10 claims per path;
  - erasure develops at most ten terms per path, through power four, and stops at 250 or 1,000 nodes.
- **Proofs.** All verdicts are conditional on the unreviewed results listed under Status. The 1,442 that TAG-N and the word route both certify share the NEED certificates of `need.py`. They are not two independent proofs.
- **Timings** come from one arm64 Mac running Python 3.13.13. The counts do not depend on them.

## 9. Implications and next question

- **What #189 asked.** H1, H2, H3 and H4 all hold. TAG-N and the audit cost about a third of a core-hour at size 15, and leave 0.44% of the normal terms. They agree with the word route wherever both give a verdict.
- **Size 15.** Conditionally, the first pass and the word route together settle all but 10,481 of the 2,369,982 closed normal terms of size 15. That is the first coverage figure for size 15. For Q001 only 1,293 of those can be counterexamples: the flow refusals that no test settles. The 9,820,641 terms of size 15 with a redex remain untested. Theorem TAG-N and Lemma F hold for every closed F, and the census's `direct14.py` already ran the flow check on terms with a redex. So the same reduction to flow refusals applies to them.
- **What it does not change.** Q001 stays open. The conditional bound of #171, size at least 15 for a closed operator with finitely many classes, at least two, does not move until every term of size 15 is settled.

**Next question:** do the complementary tests that the census ran at size 14 settle the 10,481 normal terms of size 15 that remain, and above all the 1,293 flow refusals among them, where a normal counterexample could be? At size 14, `extra14.py` ran the census routes, the template, selfcall, selfvac, WIT, BT and NEED, then erasure through power eight. Those tests settled 1,630 of the 1,684 normal terms that the first pass left, and 54 needed hand proofs.

*Forward note, 2 January 2027 ([#190](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/190)).* [size-15-extra](size-15-extra.md) runs those tests on all 10,485 terms that the first pass leaves. They settle 9,842 and leave 643, with no conflict, and they reproduce all 32 tables of the census at size 14 byte for byte. They leave 234 of the 1,297 flow refusals, and the word route settles three of those. Of the 231 that remain, 11 have a closed normal fixed point, so the published normal-point case gives them one class or infinitely many. That leaves 220. The established claims C033 and C035 on `main` settle 7 of them by independent proofs in Lean. So, conditionally, 213 flow refusals remain the only normal terms of size 15 that can be counterexamples.

## Commands

```bash
cd experiments/small-census
python3 size15tag.py
python3 size15tag.py --write
python3 size15tag.py --full /path/outside/git
python3 size15tag.py --full /path/outside/git --write
```
