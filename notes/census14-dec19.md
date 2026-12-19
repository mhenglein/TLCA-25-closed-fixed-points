# Size 14 · draft for [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171)

19 December 2026. Base `4d725effc4f3fd9dad91b8aa456a972ed5e3eb7b`.
[Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171#issuecomment-7876157717).
This is exploratory computation for [Q001](../research/questions/Q001.md).

## Route

Count all closed size-14 operators up to α, with one node for each abstraction,
application or variable occurrence. For each operator count **all** closed fixed
classes modulo β, using sufficient tests for ONE or INF. Treat every miss as
UNKNOWN. Test the normal terms first by [TAG-N](tag-need.md), then compare with
the independent syntax and simple tests of the operator audit. Seek further
certificates on the remaining terms. For the terms with redexes, transfer by
β-reduction to classified normal forms and test the residual cases directly.
Check disjoint shard membership, independent counts and syntax, conflicting
verdicts, controls and stable hashes before drawing any conclusion. A missing
row, duplicate or opposite verdict invalidates the affected run. Route validity
and review are separate from coverage. Do not infer a new lower bound from
partial coverage.

## First pass

The count recurrence and a separate sum over 41,835 unlabelled trees both give
2,624,545 terms. Weight each tree by the product of the binder depths of its
leaves, counting a closed term once per choice of indices. A tree is normal iff
no left child of an application starts with a binder. Of the terms, 563,907
are normal and 2,060,638 contain a redex.

| TAG-N | Audit ONE | Audit INF | Audit UNKNOWN |
| --- | ---: | ---: | ---: |
| Yes | 0 | 389,386 | 9,838 |
| No certificate | 148,029 | 14,970 | 1,684 |

These are **overlaps**, with 399,224 TAG-N successes. The combined pass gives
148,029 ONE and 414,194 INF, with 1,684 UNKNOWN. The audit uses the
[spine generator and simple tests](../experiments/operator-audit/check.py)
plus erasure through power four. The [197 flow refusals](../results/census14-dec19/flow.tsv)
include 125 with a NEED proof, 38 already INF by the audit and 87 still
UNKNOWN to that pair of tests. The file gives only first-pass results.

Complete developments reach a normal form of size at most 14 for 2,055,929
terms, with 17,102 different targets. The other 4,709 get direct tests. The
two independent checks of **every** transfer used the audit's development for
the recorded number of rounds and the census's leftmost-outermost reduction
with 400 steps and 4,000 nodes. They reached the same normal forms. The
raw generator and the two normal generators give the same normal set.
These statements check coverage and conversions, not the counting lemmas.

## Search and replay

The original TAG-N table lookup ends at size 13. The pilot called
`tagneed.describe` on every 1,024th normal operator, starting at zero.
It gave 410 successes in 551 cases. Two full shards also ran directly.
Searching a single tree of proof choices then became slow. I stopped that
attempt. No partial shard counts towards any result.

[paths14.py](../experiments/census14-dec19/paths14.py) uses the original
flow, NEED rules, limits and canonicalization. There is a shortcut because
**each derivation has at most one leaf**. A proof is a path of claims, each
with a base and a step. It ends with no leaf or with a leaf covered by a
claim on the path. An H claim also covers the corresponding N leaf.
At a given depth and last claim, keep one actual path per possible earlier
claim. For any next step only one such claim is needed to close the path.
Otherwise propagate each retained path, adding its new endpoint. Induction
on depth gives precisely the possible individual earlier claims for each
endpoint until success. A repeat would already give success. The search
checks at most ten claims per path, as in NEED. Each success is checked
again as a set of claims, using the original base and step derivations.
The shortcut changes the search order. A failure remains UNKNOWN.

[develop.py](../experiments/census14-dec19/develop.py) bounds intermediate
trees. The original end-of-round bound could allow huge substitutions before
it took effect. I stopped the initial audit and reran in a separate directory.
A path includes at most ten terms, starting at its input. Do not develop a
term above 250 nodes. Reject an intermediate tree above 1,000 nodes within a
round, charging the substituted argument at each use before copying it.
Erasure means a common reduct of Fᵏ p and Fᵏ I with p fresh. Substitution makes
Fᵏ constant, hence every fixed class equals the class of Fᵏ I. This includes
all closed fixed points, whether or not they have normal forms.

**Controls.** Both reruns matched their first two original shards byte for
byte (35,246 rows per comparison). The original and revised TAG-N agreed on
all 12,868 normal operators through size 11 and on the pilot. The first
developments of all 10,180 closed terms through size 10 matched the original.
The controls reject missing or duplicate indices, an out-of-shard row,
a changed digest, a conflict, an open term, trailing input, a bad proof leaf,
a missing root and an over-limit substitution. The upstream TAG-N controls
passed and caught six mutations. Its no-flow mutation has no control.

## Running the first pass

Use Python 3.12.5 and a fresh directory outside the checkout. Keep the same
code and directory when resuming a run. Completed shards have a SHA-256 file.
An interrupted shard has no valid pair and is regenerated. Never mix revisions.
The full tables stay local.

```sh
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
d=$(mktemp -d)
e=experiments/census14-dec19
python3.12 -B experiments/small-census/tagneed.py
python3.12 -B experiments/small-census/tagneed.py --mutations
python3.12 -B "$e/controls14.py"
python3.12 -B "$e/tag14.py" "$d"
python3.12 -B "$e/normal14.py" "$d" audit
python3.12 -B "$e/normal14.py" "$d" join
python3.12 -B "$e/flow14.py" "$d" "$d/flow.tsv"
python3.12 -B "$e/raw14.py" "$d"
python3.12 -B "$e/check14.py" "$d"
python3.12 -B "$e/extra14.py" "$d"
python3.12 -B "$e/direct14.py" "$d"
```

The 32 shards of each normal generator use index modulo 32 within that
generator. Join the two by syntax, never by row number. The prefix syntax
uses L for abstraction, A for application and one lowercase hexadecimal digit
for a de Bruijn index. The raw shards are consecutive intervals with endpoints
floor(i × 2,624,545 / 32). Decode every term, check scope, size and rank in
the raw grammar, and require every ordinal once. The large tables and
development logs are local.

## Baseline after the complementary tests

| Domain | ONE | INF | UNKNOWN | Total |
| --- | ---: | ---: | ---: | ---: |
| Normal | 148,065 | 415,788 | 54 | 563,907 |
| Redex, via small normal target | 792,421 | 1,263,508 | 0 | 2,055,929 |
| Redex, direct including § below | 1,360 | 3,349 | 0 | 4,709 |
| All with a redex | 793,781 | 1,266,857 | 0 | 2,060,638 |
| **All** | **941,846** | **1,682,645** | **54** | **2,624,545** |

[Detailed counts and SHA-256](../results/census14-dec19/baseline.json) ·
[54 pending normal terms in prefix order](../results/census14-dec19/normal-baseline.tsv).
These are syntax counts. Different operators can be β-equal. The digest hashes
the concatenated UTF-8 rows in raw order. Each row gives the zero-based ordinal,
source prefix, number of development rounds (0 for normal, −1 for no transfer),
target prefix (a dash for no transfer) and verdict, tab-separated with a final LF.

**Normal.** On the 1,684 UNKNOWN cases, [extra14.py](../experiments/census14-dec19/extra14.py)
runs the [census](census-13.md) with proposed routes and normal fixed candidates
through size eight, [template](template-iterates.md) with defaults,
[selfcall](divergent-selfcalls.md), [selfvac](abstraction-valued-selfcalls.md),
[WIT](witness-flow.md), [BT](binding-time-witness.md) and [NEED](need-of-z.md)
in their original priority order for the latter five, then erasure through
power eight. The three groups plus erasure are compared for opposite answers.
The NEED stage uses the path search above. Results overlap. The census gives
921 INF and 36 ONE. Its 33 dichotomies alone specify no exact count.
The template gives 790 certificates. The auxiliary normalization replay
reaches level four in 734, stops at levels one to three in 56, and reports
no mismatch. The certificate, not the bounded replay, is the proposed
justification. The last pipeline gives 1,317 INF. Erasure finds 17 joins
at power five. Combined they add 1,594 INF and 36 ONE with no conflict.

**Optional #172 check.** The [tree test at 1e8d684](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1e8d68453c1d6b2848139bc633d77189f6fb1fc1/notes/closed-tags-dec19.md)
is separate. For each of the 125 flow refusals with a need proof,
[overlap14.py](../experiments/census14-dec19/overlap14.py) independently
reruns the original NEED search and checks the hits. The tree test passes on
all 38 previously INF and 51 of the 87 first-pass UNKNOWN. It misses 36.
All 87 have other certificates in the complementary pass, so this adds
**zero** verdicts. Controls passed. On each tree success three constructed
tags were distinct and absent from a search of up to 400 reducts of at most
220 nodes. Absence within these limits proves no exclusion. No #172 result
is needed for the table.

**Transfer.** [targets14.py](../experiments/census14-dec19/targets14.py)
reruns the simple tests and TAG-N on all 17,102 targets and the complementary
tests on those left open. All have certificates. This uses no assumption that
all smaller terms are settled. All 932 distinct size-14 targets agree with the
normal table, including the one requiring a complementary test. Congruence
gives identical fixed classes for β-equal operators on every closed input.

**Direct.** For the 4,709 others [direct14.py](../experiments/census14-dec19/direct14.py)
tests erasure through power four against infinitude tests. It uses the
[routes for terms with redexes](redexes-13.md), including relevance, a small
normal form with first head, guard or protected path, a join with Ω, a first
head or a weak head cycle (80 steps and 1,000 nodes), plus TAG-N. When needed
it tries a leftmost normal form (400 steps and 1,000 nodes) and a protected
route on the first eight head reducts. On a miss it tries the NEED pipeline
on abstraction reducts of at most 32 nodes from developments or the first
four head reducts. The first pass gives 3,330 INF and 1,360 ONE without a
conflict. There are 19 misses. Only the next arguments supply their verdicts.

## The 19 remaining terms with redexes

This section is an ordinary argument, pending review. The
[checker](../experiments/census14-dec19/redex_rest14.py) matches the
[19 operators and witnesses](../results/census14-dec19/redex.tsv) exactly.

**Fourteen prefix cycles.** Write d for one complete development. The iterates
of d are cofinal among reducts. More generally the same holds for a sequence
whose next term is a reduct of the complete development of its predecessor.
Indeed for a path of m parallel rounds to an endpoint, finish the first
round to the complete development by the
[triangle property](../formal/FrontierResearch/FastestPoint/Development.lean)
and continue to the next term. By the parallel diamond, project the remaining
m−1 rounds across this continuation. This gives a common reduct reachable
from the next term in at most m−1 parallel rounds. Repeat until no rounds
remain. See also [unreadable-cycles §1](unreadable-cycles.md).

In the table, (j,k,i,l) means that removing k trailing arguments from dʲ F
exposes an application M, and dⁱ M is M with l arguments appended, i > 0.
No intermediate dᵃ M for 0 ≤ a ≤ i can be an abstraction, since a leading
binder persists. Developing a spine with such a prefix develops the prefix
and each extra argument separately. Hence every dⁿ M is an application,
by induction in blocks of i rounds. Cofinality then excludes **any**
abstraction reduct of M. Application preserves that property. By confluence
F too has no abstraction reduct. The zero-function result
[Address.zeroFunction](../formal/FrontierResearch/Address.lean) gives INF.
The checker repeats every witness with the original development. A loop
under a binder or only in an argument is insufficient. Negative controls
include λx.Ω and (λx y.y) Ω, both constant operators.

**Three wrapped calls.** Put K t = λa.t with a fresh, δ = λx.x x and

    B = λa b z₁ … zᵣ.a a (Kˢ b)       R = B B       F = δ B.

The parameters are (r,s) = (2,0), (1,1), (0,2). For a free w define

    P₀(k) = w
    Pₙ₊₁(k) = K^(kr) (R (K^(ks) Pₙ(k))).

One complete development of Fⁿ w gives Pₙ(0), since B is normal. In the
development of Pₙ₊₁(k), R becomes λb.Kʳ (R (Kˢ b)). The application to
K^(ks) Pₙ(k) was not a redex at the start of that round. Contract the
newly exposed application and advance the inner stage by induction on n.
The result is Pₙ₊₁(k+1). Every stage contains w. Cofinality and the fact
that reduction cannot restore a lost free variable prove need for every n.
The original TAG-N flow test passes on all three, so [Lemmas N and T with
the flow lemma](tag-need.md) give INF. This extends the two one-binder
patterns of [redexes-13 §5](redexes-13.md). The script checks the first
six powers and seven stage transitions per power as sanity checks only.

**Two contexts.** Let Q be either binary projection. The operator
λx y.(λz.z (x z)) (y Q) reduces to G = λx y.y Q (x (y Q)).
For n ≥ 1 set a₀ = y and aᵢ₊₁ = aᵢ Q. Unfolding G successively gives

    Gⁿ w →* λy.a₁ (a₂ (… (aₙ (w aₙ)) …)).

At the i-th application, G X aᵢ reduces to aᵢ₊₁ (X aᵢ₊₁).
All heads in the result are variables and Q is normal. Thus the result is
normal and contains w. [Lemma O](small-census.md) gives INF. The script
compares both formulas with direct normalization through n = 12.

## Baseline commands

Continue after the first-pass commands. Use a separate output directory for
compact reports. The last command alone needs the optional #172 file. Its
SHA-256 is checked. The other worker's checkout is not required.

```sh
r=$(mktemp -d)
python3.12 -B "$e/targets14.py" "$d"
python3.12 -B "$e/redex_rest14.py" "$d" "$r/redex.tsv"
python3.12 -B "$e/baseline14.py" "$d" "$r"
git show 1e8d68453c1d6b2848139bc633d77189f6fb1fc1:experiments/closed-tags-dec19/trees.py > "$d/trees.py"
python3.12 -B "$e/overlap14.py" "$d" "$d/trees.py" "$d/flow.tsv"
```
