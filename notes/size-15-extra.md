# Size 15: the complementary tests of the census

2 January 2027 · [Issue #190](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/190) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/190#issuecomment-8024692654) · base cf5863e · [script](../experiments/small-census/size15extra.py) · [results](../results/size15-extra/)

**Status: not reviewed.** Q001 stays open. This note proves nothing new. It runs the complementary tests of the size-14 census of [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171), the script `extra14.py`, on the 10,485 normal terms of size 15 that the first pass of [size-15-tag](size-15-tag.md) leaves. The verdicts rest on results that are not reviewed here:

- the census routes of `census.py`, with the closed normal fixed candidates through size eight;
- the template certificate of `template.py`, with its bounded replay;
- selfcall, selfvac, WIT and BT, and the NEED route of `need.py` with [Theorem BT under need](need-of-z.md#3-need-with-bt);
- erasure through power eight, which gives one class by Theorem TAG-N.1 of [tag-need](tag-need.md);
- for the terms that matter, Lemma F, Theorem TAG-N and its corollary in [tag-need §4](tag-need.md#4-finite-counts), and Lemma O of [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates) for the word route of [size-15-words](size-15-words.md).

The census is a frozen draft, [3465b8f](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/3465b8f3682196b6e7b9d029f1dc70072b15882a), whose branch is gone. This note uses its scripts read-only and changes none of its records.

## Result

- **Flow refusals.** The first pass leaves 1,297 normal terms of size 15 that the flow check refuses. By Lemma F and Theorem TAG-N, only these can be counterexamples. The tests give INF to 1,054 and ONE to 9, and leave 234. The word route settles three of the 234 by Lemma O, so **231 remain**, 131 with a NEED proof and 100 without.
- **Where a counterexample can be.** 11 of the 231 have a closed normal fixed point, so the census reports the dichotomy for them: one class or infinitely many, by the published normal-point case ([problem](../research/problem.md)). So 220 flow refusals remain after the census's tests. The established claims [C033](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3ea8e0391e570ffb65d716e5a41b263edd00b3f3/research/claims/C033.md) and [C035](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5f19af5ef73a280099dc0081b883e917a4e69bcd/research/claims/C035.md) on `main` are proved in Lean, independently of these tests. They give infinitely many classes to 7 of the 220 (§5). So **213 flow refusals remain** as the only normal terms of size 15 that can be counterexamples, conditionally on the results above. 118 of them have a NEED proof. [left-flow.tsv](../results/size15-extra/left-flow.tsv) lists the 231.
- **The other 9,188.** All pass the flow check, so none is a counterexample. The tests give INF to 8,574 and ONE to 205, and leave 409.
- **In all.** Of the 10,485, the tests settle 9,842 and leave 643 (6.1%), or 640 after the word route. At size 14 they left 54 of 1,684 (3.2%), and only 3 of the 96 flow refusals there.
- **No conflict.** No term gets opposite answers. No NEED proof meets an erasure join or a reduct of Gⁿ w without w, and no term of Lemma O gets ONE. C033 and C035 give infinitely many classes to 40 flow refusals. The tests give INF to 33 of them, leave 7 and give ONE to none.
- **Control.** At size 14 the run reproduces all 32 tables `extra-NN.tsv` of the census byte for byte: INF 1,594, ONE 36 and UNKNOWN 54 on the 1,684 terms.
- **Cost.** 1.67 core-hours for the tests on all 10,485, 0.57 s per term on average.
- **Hypotheses of #190.** H1 holds. H2 fails on both counts. H3 holds. H4 fails for the flow refusals; for the flow-passing terms it is not tested (§5).

## 1. Method

`size15extra.py` copies `need_routes` and `normal_tests` of `extra14.py`, with their configuration unchanged:

- the census, with the proposed routes and the closed normal fixed candidates through size eight;
- the template certificate, with its bounded replay;
- the need routes, in their priority order;
- erasure through power eight.

The only change is the prefix code, which needs the digit `e` at size 15; `decode` is that of `size15tag.py`. The verdict of a term is the census's: INF from the census, a template certificate or a need route; ONE from the census or erasure. Opposite answers stop the run. Each row is the row that `extra14.py` prints.

The inputs are the tables of `size15tag.py --full` ([size-15-tag §4](size-15-tag.md#4-the-full-first-pass-at-size-15)). The script checks their SHA-256 against [results/size15-tag/full.json](../results/size15-tag/full.json). It reads the 1,297 flow refusals that the first pass leaves from [full-flow.tsv](../results/size15-tag/full-flow.tsv), with their NEED proofs and the word route of [#188](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/188). It runs the tests on all 10,485 terms, in whole units in order as `extra14.py` runs a shard, and times each term with `time.process_time`. The rows of all 10,485 stay outside Git in `extra15.tsv`, and [full.json](../results/size15-extra/full.json) records its SHA-256. A uniform sample of 200 of the other 9,188, drawn with `random.Random(190)`, is committed in [sample.tsv](../results/size15-extra/sample.tsv) so that the default run can recheck rows.

**Diagnostics.** On the terms that the tests leave, the script adds two checks that give no verdict:

- on the flow refusals, BT under need on F, `bindtime.bt(F, assume_need=True)`, which Theorem BT under need turns into a certificate once need is proved;
- on all of them, `need.loses`, which looks for a reduct of Gⁿ w without w for n ≤ 5, by the normal form or a bounded breadth-first search. Such a reduct refutes need, and Theorem TAG-N.1 then gives one class.

## 2. The control at size 14

The script regenerates the census's `normal.tsv` of size 14 with the first pass of `size15tag.py`, and checks its SHA-256 against [census14-first-pass.sha256](../results/size15-tag/census14-first-pass.sha256). It then runs the tests on the 1,684 UNKNOWN terms, shard by shard in the order of `extra14.py`. The SHA-256 of each table is compared with the census's digest in [census14-extra.sha256](../results/size15-extra/census14-extra.sha256). With `--full` all 32 tables match byte for byte, with INF 1,594, ONE 36 and UNKNOWN 54 as in the census. The default run checks shards 0 to 3, 212 terms.

**Mutants.** The control must fail when the tests change. Each of these changes is caught:

- template certificates dropped, need routes dropped, or census verdicts dropped: by the digest;
- two digits of the prefix swapped: by the digest;
- census verdicts set to ONE: by a conflict, which stops the run;
- one byte of a table changed: by the digest.

## 3. The flow refusals (H2, H3)

| | INF | ONE | UNKNOWN | all |
|---|---:|---:|---:|---:|
| NEED proof | 921 | 0 | 134 | 1,055 |
| no NEED proof | 133 | 9 | 100 | 242 |
| all | 1,054 | 9 | 234 | 1,297 |

Each test on its own, where a term may have several certificates:

- the census: INF 691, ONE 9, the dichotomy 48, unsettled 549. INF comes from T-SELF 337, SHAPE 171, T-EVAL 85, C004 69, K-INCL 27 and VCALL 2;
- the template: 879 certificates;
- the need routes: C002 261, NEED 142, BT 60, WIT 33, ZERO 25, INJ 10, none 766;
- erasure through power eight: no join.

The nine ONE all come from the census, three each from SHAPE, T-EVAL and T-SELF, and none has a NEED proof. Lemma O settles four flow refusals. The tests give INF to one of them, `LLLAAA1A2A2L110`, and leave the other three. So 231 remain. At size 14 the audit left 96 flow refusals, 87 with a NEED proof and 9 without ([size-15-tag §4](size-15-tag.md#4-the-full-first-pass-at-size-15)). The same tests settled all 87 and 6 of the 9. At size 15 they leave 134 of the 1,055 with a NEED proof and 100 of the 242 without.

**H3.** No term gets opposite answers. Two further checks hold:

- by Lemma N an erasure join or a reduct of Gⁿ w without w refutes need, and no flow refusal with a NEED proof has either;
- Lemma O gives infinitely many classes, and no term of Lemma O gets ONE.

## 4. The other 9,188 (H1, H2)

All 9,188 pass the flow check, so by Lemma F and Theorem TAG-N each has one class or infinitely many. The tests give INF to 8,574 and ONE to 205, and leave 409 (4.5%). Each test on its own:

- the census: INF 4,700, ONE 205, the dichotomy 146, unsettled 4,137;
- the template: 3,876 certificates;
- the need routes: WIT 3,573, INJ 2,405, ZERO 540, BT 362, CYCLE 80, C002 3, none 2,225;
- erasure: 118 joins, all on terms that the census also gives ONE.

The committed sample of 200 leaves 5 (2.5%, Wilson 95% interval 1.1% to 5.7%), which contains the full rate. [left-other.tsv](../results/size15-extra/left-other.tsv) lists the 409.

**Cost.** CPU seconds per term, measured with `time.process_time` around each test on an arm64 Mac:

| terms | core-hours | mean | median | 99th percentile | max |
|---|---:|---:|---:|---:|---:|
| 1,297 flow refusals | 0.202 | 0.56 s | 0.39 s | 3.1 s | 7.8 s |
| 9,188 others | 1.467 | 0.58 s | 0.24 s | 5.8 s | 84.5 s |
| 1,684 control terms | 0.145 | 0.31 s | 0.15 s | 2.1 s | 22.8 s |
| 640 diagnostics | 0.446 | 2.5 s | 0.39 s | 59.4 s | 194 s |

So H1 holds: 1.67 core-hours against a bound of 10. H2 fails. 643 of the 10,485 stay UNKNOWN (6.1%), and 640 after the word route, against a bound of 5%. 231 of the 1,293 flow refusals that Lemma O leaves stay, against a bound of 100.

## 5. What is left (H4)

**The 231 flow refusals.** The census reports the dichotomy for 11 of them, 9 with a NEED proof and 2 without. The other 220 are unsettled by the census, 122 with a NEED proof and 98 without. `need.loses` finds a reduct without w for none of the 231, so it refutes need for none of the 100 without a NEED proof. BT under need on F fails on all 131 with a NEED proof, as it must: the NEED route of the tests tries F first. It passes on 5 of the 100 without one:

- `LLA0AA1A0L1LA22` λx y.y (x (y (λz.y)) (λz.x x))
- `LLA0AAA1L10LA22` λx y.y (x (λz.y) y (λz.x x))
- `LLLA1A2A2AA0L11` λx y z.y (x (x (z (λu.z) y)))
- `LLLA1AA0L1AA221` λx y z.y (z (λu.z) (x x y))
- `LLLA1AA2AA00L22` λx y z.y (x (z z (λu.y)) x)

For these five, a proof of need would give infinitely many classes, by Theorem BT under need.

**H4.** The three groups of the size-14 hand proofs are ways to prove need. The census then settled its 54 terms through one of three results:

- the flow lemma with TAG-N, in 51 rows;
- BT under need, in rows 18 and 24;
- Lemma O, in row 42.

Rows 18, 24 and 42 are the three flow refusals among the 54, all without a NEED proof. Two of the five above are rows 18 and 24 with λz.x x in place of x x:

| size 14 | size 15 |
|---|---|
| 18: λx y.y (x (y (λz.y)) (x x)) | λx y.y (x (y (λz.y)) (λz.x x)) |
| 24: λx y.y (x (λz.y) y (x x)) | λx y.y (x (λz.y) y (λz.x x)) |

So the hand proofs of need for rows 18 and 24 may extend to them. Row 42, λx y z.z (x x (y (λu v.z))), has a counterpart with one more vacuous binder, `LLLA0AA22A1LLL3` λx y z.z (x x (y (λu v w.z))), among the 11 with the dichotomy.

All 231 are flow refusals, so the first route is closed for them. 131 of them already have a NEED proof. For the 100 without one, a proof of need settles at most the 5 above, unless Lemma O applies. So H4 fails for the flow refusals: apart from at most those 5, none fits the routes of the hand proofs. As the issue asks, left-flow.tsv records each of the 231 with its NEED status.

**The 409 that pass the flow check.** They are of the kind that the hand proofs handled. A proof of need gives INF by Theorem TAG-N.2, and a refutation gives ONE by Theorem TAG-N.1. `need.loses` refutes need for two of them, so by Theorem TAG-N.1 each has exactly one class:

- `LLA0A1LLAA22A11` λx y.y (x (λz u.y y (z z))), with a reduct of G³ w without w;
- `LLLAA01AA2L2A20` λx y z.z y (x (λu.y) (x z)), at n = 5.

This note records them but counts only the census's verdicts, so that the counts stay comparable with size 14. Whether the other 407 fit the three groups is not tested here. The census reports the dichotomy for 6 of the 409.

**Independent results on `main`.** Two established claims settle flow refusals of size 15 by proofs in Lean that do not depend on the census, NEED or TAG-N:

- [C033](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3ea8e0391e570ffb65d716e5a41b263edd00b3f3/research/claims/C033.md) gives infinitely many classes to the 16 of the 1,293 that use their first bound variable once ([cases.tsv](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3ea8e0391e570ffb65d716e5a41b263edd00b3f3/results/size15-transfer/cases.tsv));
- [C035](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5f19af5ef73a280099dc0081b883e917a4e69bcd/research/claims/C035.md) gives them to 24 terms with two unary calls ([pairs.tsv](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5f19af5ef73a280099dc0081b883e917a4e69bcd/results/size15-transfer/pairs.tsv)).

Matched by prefix with [flow.tsv](../results/size15-extra/flow.tsv), the tests of this note give INF to 15 of the 16 and to 18 of the 24, and ONE to none. The other 7 are among the 231:

| prefix | operator | NEED proof | claim |
|---|---|---|---|
| `LLAA00A1LA0A1L1` | λx y.y y (x (λz.z (y (λu.z)))) | no | C033, row 4 |
| `LLA0A1LAA11A2L1` | λx y.y (x (λz.y y (x (λu.z)))) | no | C035, row 5 |
| `LLAA00A0A1LA2L1` | λx y.y y (y (x (λz.x (λu.z)))) | no | C035, row 9 |
| `LLAA0A1LA20A0L1` | λx y.y (x (λz.x z)) (y (λz.y)) | yes | C035, row 18 |
| `LLAA0A1LA2L1A00` | λx y.y (x (λz.x (λu.z))) (y y) | yes | C035, row 19 |
| `LLLA0AA11A2A2L1` | λx y z.z (y y (x (x (λu.z)))) | yes | C035, row 32 |
| `LLLAA11A0A2A2L1` | λx y z.y y (z (x (x (λu.z)))) | yes | C035, row 38 |

None of the 7 has the dichotomy. So 224 of the 231 remain, and 213 of those have no closed normal fixed point in the census's search: 118 with a NEED proof and 95 without. The five terms where BT passes under need are among the 213. The match is not part of `size15extra.py`; the last two commands at the end reproduce it.

## 6. Validation

`size15extra.py` prints 5 checks, each PASS or FAIL, and exits 1 if one fails. Its default run takes about 60 seconds of wall time with 6 workers.

| Check | What it tests |
| --- | --- |
| `sources` | the SHA-256 of the two copies and the ten modules, as in `size15tag.py` |
| `control` | the census's `normal.tsv` of size 14, and its tables `extra-00.tsv` to `extra-03.tsv`, byte for byte |
| `recheck` | 64 rows of flow.tsv and 32 of sample.tsv, chosen with seed 190, against a new run of the tests |
| `mutants` | the six changes of §2, each caught |
| `digest` | [summary.json](../results/size15-extra/summary.json) against the run, except the timings |

`--full DIR` runs the control on all 32 tables and adds the check `full`. It compares the receipt with full.json, and the run's tables with flow.tsv, sample.tsv, left-flow.tsv and left-other.tsv. With `--write`, the script writes nothing unless the other checks pass and no test conflicts.

Locally, on Python 3.13.13 under arm64 macOS, `--full --write` passed sources, control and mutants, and the default run passed 5 of 5. The default run and `--full` were then run from a clean clone of the commit that adds this note. The clone also ran `size15tag.py --full` to regenerate the tables, the default run of `size15tag.py`, and `scripts/reproduce.py`. The results are recorded on [#190](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/190).

## 7. Failed and inconclusive attempts

- **A prototype on an overloaded machine.** A first prototype ran the tests on the 1,297 flow refusals with six workers while load averages stood near 200. After about an hour it had finished 1,226 terms. I stopped it, and `size15extra.py` reran everything. A later cleanup of the scratch folder removed the prototype's output, so it is not compared.
- **A sample instead of all 9,188.** The first version of `--full` ran a sample of 200 of the 9,188 other terms, as the claim planned. When the machine was fast again, I extended it to all 9,188, as the claim allowed. The flow refusals and the control gave the same counts in both versions.
- **Tables removed during the run.** The same cleanup removed the size-15 tables while the second version ran, after the script had read them and checked their SHA-256. The run completed, and `extra15.tsv` matches the digest in full.json. The clean clone regenerates the tables with `size15tag.py --full`.
- **Wall time.** full.json records 693,268 s of wall time, because the machine slept for about a week during the run. Only the CPU times mean anything.

## 8. Limits

- The verdicts hold only if the results listed under the status hold.
- The diagnostics are bounded: n ≤ 5, with a breadth-first limit of 3,000 terms. A failed search proves nothing, and a passing BT under need proves nothing without need.
- The dichotomy rests on the published normal-point case, applied to the closed normal fixed points that the census finds by search.
- Terms with a redex are not covered here; [#191](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/191) asks about them.
- The costs were measured on one machine in low-power mode, at times under heavy load.

## 9. Implications and next question

- Conditionally, every normal term of size 15 has one class or infinitely many, except the 213 flow refusals that neither the census's tests nor C033 and C035 settle. 118 of them have a NEED proof, and the flow check, BT under need and every census route fail on them.
- For those 118, need is not the obstacle, as it was for most terms at size 14. The obstacle is (ii⁺), which the flow check could not certify. By the corollary of tag-need §4, a counterexample among them would have universal reducts: for every closed normal e, some reduct of D D p contains Ω (λz.e).
- At size 14 the tests left 3 flow refusals, and hand proofs settled them. At size 15 they leave 231. The census's tests alone will probably not close larger sizes.

**Next question:** among the 213 flow refusals of size 15 that remain, which have a reduct of D D p with Ω as an operator, so that (ii⁺) really fails, and which does the flow check refuse only for lack of precision? For the 118 with a NEED proof, a finer certificate of (ii⁺) would give infinitely many classes by Theorem TAG-N.2. A reduct with Ω as an operator would put a term in the third case of Theorem TAG-N, where a counterexample would have to be.

## Commands

```sh
python3 experiments/small-census/size15tag.py --full DIR              # the tables of size 15, about 8 minutes
python3 experiments/small-census/size15extra.py                       # sources, control on 4 shards, recheck, mutants, digest
python3 experiments/small-census/size15extra.py --full DIR --jobs 8   # all 32 shards and all 10,485 terms
grep -v '^#' results/size15-extra/left-flow.tsv | cut -f2,3 | sort | uniq -c
git show 3ea8e03:results/size15-transfer/cases.tsv 5f19af5:results/size15-transfer/pairs.tsv \
  | awk -F'\t' 'NR==FNR {if ($2 ~ /^L/) k[$2]; next} ($1 in k) {print $2}' - results/size15-extra/flow.tsv | sort | uniq -c
git show 3ea8e03:results/size15-transfer/cases.tsv 5f19af5:results/size15-transfer/pairs.tsv \
  | awk -F'\t' 'NR==FNR {if ($2 ~ /^L/) k[$2]; next} ($1 in k) {print $1, $2, $3}' - results/size15-extra/left-flow.tsv
```
