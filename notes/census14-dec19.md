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
development logs are local. Complementary checks are in progress.
