# Size 14 · draft for [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171)

19 December 2026. Base `4d725effc4f3fd9dad91b8aa456a972ed5e3eb7b`.
[Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171#issuecomment-7876157717).
This is exploratory work on [Q001](../research/questions/Q001.md).

## Proposed result

All 2,624,545 size-14 operators have a proposed verdict. The counts are
**conditional on the counting lemmas and the ordinary proofs below**.
These include unreviewed work. No formal replay of the census is claimed.

| Operator syntax | ONE | INF | UNKNOWN | Total |
| --- | ---: | ---: | ---: | ---: |
| β-normal | 148,065 | 415,842 | 0 | 563,907 |
| With redexes | 793,781 | 1,266,857 | 0 | 2,060,638 |
| **Total** | **941,846** | **1,682,699** | **0** | **2,624,545** |

[Final counts and digests](../results/census14-dec19/final.json) ·
[Baseline before the last 54 proofs](../results/census14-dec19/baseline.json) ·
[Tests on those 54 operators](../results/census14-dec19/normal-last.tsv) ·
[Local table digests](../results/census14-dec19/shards.sha256) ·
[Source hashes](../results/census14-dec19/sources.sha256).

The complete replay into a new directory matched all 227 local tables
byte for byte. Both directories pass the SHA-256 manifest. The compact
reports also match, including the row digest
`6883f555df23288bb1bec6f79dba7f29c23b6d1e0c9509b3909a10c93772da4c`.
The first complete count was [9860f70](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/9860f70b2aca9bb1b0590aa3f6525b4615ff9fe0).
The additional checks here preserve its rows.

ONE counts a single closed fixed class. INF counts infinitely many.
Each verdict quantifies over arbitrary closed inputs, including unsolvable
terms. Several operators can represent the same β-class. The count of
operators is up to α only. Conditional also on the results through size 13,
every closed representative of an operator with a finite number of fixed
classes greater than one would have size at least 15. Q001 remains open.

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

Use Python 3.12.5 and a fresh directory outside the checkout.
Use the whole draft revision for all stages. The source manifest covers
all Python files in the three experiment directories and returns.py. The
optional external tree checker has its own pinned hash. Keep the same
code and directory when resuming a run. Completed shards have a SHA-256 file.
An interrupted shard has no valid pair and is regenerated. Never mix revisions.
The full tables stay local.

```sh
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
d=$(mktemp -d)
e=experiments/census14-dec19
for name in tagneed need bindtime witness selfcall selfvac template
do
  python3.12 -B "experiments/small-census/$name.py"
  python3.12 -B "experiments/small-census/$name.py" --mutations
done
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

There is a later, disjoint extension of this comparison. Of the remaining
72 flow refusals, 31 have a positive erasure and are excluded. For 33
[Guard.Safe](../formal/FrontierResearch/Guard.lean) gives need. Indeed,
for F = λx.B form U₀ = w and Uₙ₊₁ = B[x := Uₙ]. Every Uₙ uses w and
is safe for w by Safe.subst. Guard.retained gives N(Uₙ), hence N(Fⁿ w)
by confluence. For five more the symbolic template gives normal forms
containing w, including two where bounded replay stopped early.
For three more use the proofs below on 18, 24 and 42. The tree test passes
on 33, four and three respectively. Thus **40 of these 41** have a tree
certificate conditional on the later proofs of need. Adding the first
89 gives 129 of 166, with 37 misses. All 166 already have INF arguments
without this check. The 36 earlier misses and one later miss remain
UNKNOWN to this test.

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

## The 54 normal cases

**Ordinary proofs with finite checks, awaiting review.** Numbers in this
section refer to [the baseline list](../results/census14-dec19/normal-baseline.tsv).
[The follow-up table](../results/census14-dec19/normal-last.tsv) records the
test for each row. All 54 give INF under the stated dependencies. These
numbers are unrelated to the 54 of #172.

Write G₀ = w for a fresh free variable and Gₙ₊₁ = F Gₙ. N(M) means that
every reduct of M contains w free. This property is invariant under β by
confluence, since a reduct cannot acquire a lost free variable. Need for F
means N(Gₙ) for every n. We can test N under binders by using fresh variables
different from w. For example if N(M a) for fresh a then N(M), since a
reduct of M missing w would still miss it when applied to a. Put K X = λb.X
for b fresh. All replacements avoid capture.

To turn need into INF we use three existing results.

- In 51 rows the [flow lemma and TAG-N](tag-need.md) apply directly once
  need is proved. The check is on D D p with D = λd p.F (d d p).
- For 18 and 24, the flow check refuses. Both pass
  [BT under need](need-of-z.md#3-need-with-bt) on F itself. Only the
  separate proofs of need below discharge this assumption.
- For 42 we show normal forms containing w and use [Lemma O](small-census.md).

The first two routes use ordinary arguments that still need review.
The [checker](../experiments/census14-dec19/last14.py) requires the relevant
separation test for each matched row. It checks open β-reductions by congruence
and weak head steps, comparing two capture-avoiding substitutions on each
contracted redex. Its finite equations and base checks do not prove induction
on all iterates or all reducts.

**A direct alternative for 18, 24 and 42.** These three have a particularly
simple version of the [closed tag test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1e8d68453c1d6b2848139bc633d77189f6fb1fc1/notes/closed-tags-dec19.md).
Every abstraction λa.B in D D p has at least one of these properties.

1. B has an abstraction reduct.
2. a is absent from B.
3. B has head a with at most one argument and no leading binders.

In F this follows by inspection of each binder. In D = λd q.F (d d q)
the d-body begins with a binder and the q-body reduces to an abstraction,
since F begins with two binders. The disjunction persists under any
reduction. To see this, follow each surviving or copied binder. A step in
its body preserves (1) by confluence and persistence of a leading binder.
It preserves (2) because reduction cannot add free variables, and (3)
because all redexes are in arguments. Substitution for an outer variable
preserves (1) by substitution of the reduction, (2) by capture avoidance,
and (3) because it cannot alter the head or argument count. Every new
binder in a contractum is a copy of one already considered. This proves
the invariant also for steps strictly above the binder.

For m ≥ 2 put eₘ = λa.a a … a with m arguments to the head a. It violates
all three properties. No reduct contains eₘ, hence none contains
Ω (λz.eₘ). Once need is proved, [Lemmas N and T](tag-need.md) separate
all the D D (Ω (λz.eₘ)). Thus the last 54 can all be counted by tags
with no appeal to BT or Lemma O for these three rows. The original
checks remain in the table.

### 1. Arguments that preserve need (25 rows)

This test permits the argument of a recursive call to change at every level.
Fix w as above. Put I(M) when M has no abstraction reduct, and P(M) when
N(M U₁ … Uₖ) holds for **all** k ≥ 0 and arbitrary arguments, possibly open.
Write ⊤ for all terms. For predicates X and Y let X → Y denote the terms M
such that M a satisfies Y for every a satisfying X. All these predicates
are β-invariant. For I this uses confluence and persistence of a leading
abstraction. Define

    A = P → P                 S = A → P
    B = ⊤ → A                 T = S ∩ (B → A)
    J = A ∩ (⊤ → I)          V = J → P.

The variable w has P, since all occurrences at the head survive. A term
with P still has P after any application. Thus P implies A, B and T.
An inert term, one with I, has J. Indeed application to any argument
preserves I. If the argument has P, every reduct of the whole spine keeps
a reduct of that argument, since no application on that spine can fire.
Thus the application has P. Also J implies A, and T implies S which implies V.
Each of S, T and V implies N, by applying to a fresh variable with I.

It suffices to check one of the following implications uniformly in the
open argument g. The base case G₀ satisfies each hypothesis. Induction then
gives need.

| Check | Operator numbers |
| --- | --- |
| g ∈ S implies F g ∈ S | 3, 4, 5, 6, 7, 8, 10, 14, 15, 22, 23, 30, 32, 44 |
| g ∈ T implies F g ∈ T | 1, 2, 13, 16, 47, 53 |
| g ∈ V implies F g ∈ V | 9, 11, 12, 18, 34 |

[arrows14.py](../experiments/census14-dec19/arrows14.py) checks these
implications by structural induction. In an environment assigning arbitrary
terms with the assumed properties, a variable has its assumptions. At an
application use arrow elimination, persistence of P under application and
the implications just proved. Under a binder, to show X → Y, assume X for
the bound variable and show Y for the body. To show P for a binder, it
suffices to prove P for the body with the bound variable arbitrary. This
covers every nonempty argument list. A fresh first argument gives N for
the empty list. Intersections require both checks. Thus the checker uses
only sufficient conditions. It rejects all 148,065 normal ONE controls.

For instance in 1, assume g ∈ T. For y ∈ A the term λz u.y (K u) has B
since P(u) implies P(K u). Thus g applied to it has A, and g applied once
more has P. Applying y gives P. For y ∈ B the result y (…) has A without
any premise on its argument. These are precisely the two requirements of T.
In 18, y ∈ J gives I(y (K y)), hence J for that term. Now g ∈ V gives
P(g (y (K y))), which persists when applied to g g. Applying y keeps P.

**Rows 19 and 20.** Write Φ y = λz.y (K z) or λz u.y z respectively.
Both maps send A to A. For n ≥ 1, Gₙ (K X) reduces to X because Gₙ has a
single argument to its head variable. Thus Gₙ₊₁ y reduces to y (Gₙ (Φ y)).
At n = 0 the expression is y (w (K w) (Φ y)). For y ∈ A the base has P,
and induction gives Gₙ ∈ S for every n. This proves need.

### 2. Self-calls and calls with one extra binder (21 rows)

Here Dₙ = Gₙ Gₙ and Aₙ = Gₙ (K Gₙ). The letter A with a subscript is a term,
distinct from predicate A above. We show N(Gₙ) and also P(Dₙ) or N(Dₙ)
as specified below, or N(Aₙ) on the five rows that use Aₙ. At n = 0 both
auxiliary terms have P. The arguments use grammars closed under **any**
β-step, including steps under abstractions and inside discarded arguments.

We first give the closure arguments. Fix H with N(H) and free variables
among w. A letter h stands for an arbitrary reduct of H, independently
chosen at each occurrence. Each h still has N. In each grammar Q may always
be extended to Q M for arbitrary M, or to K Q. Such extensions preserve
membership under a step at their boundary. The only abstraction admitted
as a Q is K Q′ and its application reduces to Q′. Every Q will contain
w free, hence will have P by reduction closure and closure under application.
All K binders are fresh.

1. **Direct duplication.** Suppose H = λy.Kʳ (y y U⃗). Allow h h in Q.
   This shape survives every reduction of H, with possibly changed arguments
   U⃗. Contracting h₁ h₂ gives Kʳ (h₂ h₂ U⃗′), still in Q.
2. **Nested duplication.** Suppose H = λy.y (y y U⃗) V⃗. Allow h h and h Q
   in Q. The first reduces at the root to h₂ (h₂ h₂ U⃗′) V⃗′ and the second
   to Q (Q Q U⃗′) V⃗′. Both belong. The occurrences of y displayed in H
   are variable heads and persist.
3. **A wrapped argument.** Suppose H has either shape

       λy.Kʳ (y U y V⃗)       or       λy.Kʳ (y U (K (y W)) V⃗).

   Allow R ::= h | (K R) M, and allow R (K R) in Q. Each R contains w,
   and reducing one (K R) M at the root returns R. When h (K R) fires, its
   first two arguments produce (K R) U′, which is an R by the grammar,
   applied to either K R or K ((K R) W′). That operand is again a K of
   an R. Outer K binders and further arguments are allowed. Thus H (K H)
   has P. If the first shape has U = y (K y) Z, also allow h h and h Q.
   Then h₁ h₂ produces the prefix h₂ (h₂ (K h₂) Z′) inside Kʳ, and h Q
   produces a spine headed by Q. Thus H H has P in this subcase too.
4. **Argument expansion.** Write Jₛ M = λa.Kˢ (M a), with fresh binders.
   Suppose H = λy.Kʳ (y (Jₛ y) Z) with Z independent of y and N(Z).
   Admit as R every λy.Kⁱ (y (Jₛ y) Z′) for i ≥ 0 and Z′ a reduct of Z,
   and every Jᵢ R. These terms contain w. A contraction of the inner R y
   in Jᵢ R either exposes the first shape or another J applied to an R,
   adding the two counts of K binders. All other reductions stay in their
   components. Allow R R in Q. At the root the first shape gives
   Kⁱ (R₂ (Jₛ R₂) Z′) and the second gives Kⁱ (R′ R₂). Both belong.

The grammars are least sets generated by the indicated rules. In each
case induction on a generating derivation handles steps inside a component.
A fresh binder never captures w. Arbitrary arguments may disappear, but
each base alternative retains an h or an R containing w. In rule 4 the
first shape retains Z′ instead. This proves the claimed closure and P.

**Using the grammars.** In the table D = Dₙ₋₁, E = Dₙ₋₂, A = Aₙ₋₁ and
g = Gₙ₋₁. C is the binary projection of the row. H is the indicated reduct
of Gₙ. A displayed K around a body means a vacuous binder. The reductions
are checked with a variable in place of Gₙ₋₁ for rows starting at n = 1,
or Gₙ₋₂ for rows starting at n = 2.

| Rows | First n | H | Rule and conclusion |
| --- | ---: | --- | --- |
| 25 | 1 | λy.y y (D (g (K y))) | 1, P(Dₙ) |
| 26 | 1 | λy.y y (g (K y) D) | 1, P(Dₙ) |
| 37, 38 | 1 | λy.y y D (g (K y)), or the last two arguments swapped | 1, P(Dₙ) |
| 50, 51 | 1 | λy.K (y y D C) | 1, P(Dₙ) |
| 17, 21, 24 | 2 | λy.y (y y D) | 2, P(Dₙ) |
| 27 | 2 | λy.y (y y) (y D) | 2, P(Dₙ) |
| 31 | 2 | λy.y y (K D) | 1, P(Dₙ) |
| 33 | 2 | λy.y (y (K y) D) y | 3, P(Dₙ) |
| 39 | 2 | λy.y (y (K y) E) y D | 3, P(Dₙ) |
| 28 | 2 | λy.y A y | 3, P(Aₙ) |
| 40, 41 | 1 | λy.y A y C | 3, P(Aₙ) |
| 29 | 2 | λy.y A (K (y (K (Gₙ₋₂ (K² y))))) | 3, P(Aₙ) |
| 48 | 2 | λy.K (y A (K (y (Gₙ₋₂ (K² y))))) | 3, P(Aₙ) |
| 35 | 1 | λy.y (J₁ y) (K D) | 4, P(Dₙ) |
| 36 | 1 | λy.y (J₂ y) D | 4, P(Dₙ) |
| 49 | 1 | λy.K (y (J₁ y) D) | 4, P(Dₙ) |

For example on 39, g (K y) reduces to y (K y) E. On 29 it reduces to
y (K (Gₙ₋₂ (K² y))). On 48 it reduces to K (y (Gₙ₋₂ (K² y))).
No normalization of D or A is assumed.

In each row the preceding auxiliary fact gives N(H). The displayed D or A
is protected by variable heads and binders, with two details. Row 25
uses P(D) since D is applied. In 26, g (K y) is inert. It has head w
at n = 1 and reduces to y (Gₙ₋₂ (K² y) E) at n ≥ 2. Thus no reduct
can erase its argument D. Now the specified grammar yields the next
auxiliary fact. This is induction in n, with no use of N(Gₙ) to establish
itself.

For rows starting at n = 2, G₁ is normal after substituting w and contains w.
Only N of the auxiliary term at n = 1 is needed. Direct normalization of
D₁ on 17, 24, 27, 31, 33 and 39 gives normal forms containing w of sizes
192, 111, 76, 49, 83 and 75 respectively. A₁ on 28, 29 and 48 gives
46, 40 and 45. On 21, write H = λy.y (w (K (y y)) (w w)).
Then H H → H M with M = w (K (H H)) (w w), and H M reduces to a
spine headed by w. This gives N without a normal form. The checker
requires the normal forms or this head. A timeout gives no evidence.

### 3. Nested calls (six rows)

Here all letters used for arguments or binders are fresh unless a term is
specified. A formula with a binder on the right describes a reduction
of the corresponding function, even before it receives its arguments.

**Row 42.** Keep Dₙ = Gₙ Gₙ from §2. Write L X = λt.t X. For n ≥ 1,

    Gₙ y z       →* z (Dₙ₋₁ (y (K² z)))
    Dₙ           →* λz.z (Dₙ₋₁ (Gₙ (K² z)))
    Gₙ (K² z)   →* L (Dₙ₋₁ (K z))
    Dₙ (K z)    →* z.

The last line uses only the single immediate argument to the head z in
the second line, renaming the bound z first. Thus

    D₁     →* λz.z (w w (L (w w (K z))))
    Dₙ₊₁  →* λz.z (Dₙ (L z))                   for n ≥ 1.

For every n,m ≥ 1 the term Dₙ (Lᵐ z) has a normal form headed by w with
no leading binder. Induct on n, simultaneously for all m. At n = 1 reduce to

    w w (L (w w (K (Lᵐ z)))) (Lᵐ⁻¹ z).

At the next step Dₙ₊₁ (Lᵐ z) reduces to Dₙ (Lᵐ⁺¹ z) (Lᵐ⁻¹ z). Appending a
normal argument to the inductive normal form creates no redex. This proves
the claim. It follows that each Dₙ has a normal form containing w,
including D₀ = w w. In the first line, applying that normal form to
y (K² z) either appends a normal argument or substitutes a normal term
headed by y for the outer bound variable. This preserves w and introduces
no redex. Hence Gₙ has a normal form containing w for every n. Lemma O applies.

**Row 43.** For this and the following rows set Tᵢ X = Gᵢ (Gᵢ X).
For i ≥ 1,

    Gᵢ y z →* y (Tᵢ₋₁ (z (K² y)))
    Tᵢ q   →* λz.q (Tᵢ₋₁ ((Tᵢ₋₁ (z (K² (Gᵢ q)))) (K² q))).

Whenever q is inert, Tᵢ q X is inert for every X, by the second line
and β-invariance of I. This also holds for T₀ q = w (w q).
We show N(Tᵢ q) for all inert q by induction on i. The base has head w.
In the step z (K² (Gᵢ q)) is inert. Applying Tᵢ₋₁ to it and then applying
the result to K² q again gives an inert term. Hence the outer Tᵢ₋₁ in
the second line has an inert argument. Its result has N by induction.
The head q is inert, so the result stays present under reduction.
This proves N(Tᵢ q), and the first line gives N(Gᵢ).

**Rows 45 and 46.** For either choice of binary projection C and i ≥ 1,

    Gᵢ y z →* y (Tᵢ₋₁ z) C
    Tᵢ X   →* λz.X (ρᵢ z) C C                where ρᵢ z = Tᵢ₋₁ (Tᵢ₋₁ z).

Every nonempty composition of the Tᵢ applied to a fresh variable a has N.
Induct on the maximum index. Expand from the outside. If T₀ occurs, this
exposes head w, possibly under a binder and with further arguments. This
also settles the base. If every index is positive, a word with indices
i₁,…,iₘ in order from outside to inside reduces to

    λz.a (ρᵢₘ (… (ρᵢ₁ z) …)) C … C

with 2m trailing copies of C. The argument is a nonempty word with smaller
maximum index applied to z. It has N by induction, and a protects it.
This proves the claim and hence need by the first line.

**Rows 52 and 54.** Put Eᵢ X = Tᵢ (K X) and Vᵢ X = Gᵢ (K X).
Write Rᵢ for Eᵢ on 52 and Tᵢ on 54. For i ≥ 1, direct contractions give

    52     Gᵢ y z u →* y y (Eᵢ₋₁ z)
    54     Gᵢ y z u →* y (K y) (Tᵢ₋₁ z)
    both   Vᵢ X     →* λa b.X (Rᵢ₋₁ a)
    both   Eᵢ X     →* K² (X (Eᵢ₋₁ (Vᵢ X)))
    54     Tᵢ X     →* K² (X (K X) (Eᵢ₋₁ (Gᵢ X))).

It suffices to prove N(Rₙ z) for each n. The base R₀ z has head w.
Fix n ≥ 1. Set Aₙ = Vₙ z on 52 and Aₙ = Gₙ z on 54. Define
Aᵢ = Vᵢ Aᵢ₊₁ downwards for 1 ≤ i < n. Put Mᵢ = Eᵢ₋₁ Aᵢ. Then

    Rₙ z →* K² (z Mₙ)      on 52,     K² (z (K z) Mₙ) on 54
    M₁    = w (w (K A₁))
    Mᵢ   →* K² (Aᵢ Mᵢ₋₁)                             for 2 ≤ i ≤ n.

Expanding the A's upwards gives, for 1 ≤ i ≤ n,

    Aᵢ X →* K^(n−i+1) (z [K z] (Rₙ₋₁ (Rₙ₋₂ (… (Rᵢ₋₁ X) …)))).

Here the list runs from n−1 down to i−1 inclusive, and the extra argument
in brackets occurs only on 54. Indeed each Vᵢ with i < n contributes one
vacuous binder and passes Rᵢ₋₁ X to Aᵢ₊₁. The final Aₙ gives the indicated
head, the last R, and one more vacuous binder.

For 2 ≤ i ≤ n we prove by induction that Mᵢ reduces to K² B for some B
with N. When i = 2 the innermost application is R₁ M₁. The formulas for
E and T reduce this to K² of a term headed by w, since M₁ has that head.
For any j ≥ 1, Eⱼ (K² B) reduces to K³ B, and on 54 Tⱼ (K² B) reduces to
K² B. Thus every further R preserves the two outer vacuous binders and
need of the body. For i > 2 the inductive hypothesis on Mᵢ₋₁ lets us use
this rule from the first application onwards. Finally z protects the
result and the vacuous binders preserve N. This proves the assertion
about Mᵢ. Together with the base M₁ it gives N(Rₙ z) and hence need.

## A shorter review of the complementary cases

This gives an alternative partition of the **1,594** normal INF additions
in the baseline. It avoids dependence on the recursive census calls and
on any template whose four-level check stopped early. The
[script](../experiments/census14-dec19/supplement14.py) and the
[57 exceptional rows](../results/census14-dec19/supplement.tsv) can be
checked separately. The two elementary transfers used here are as follows.

- **K.** Let K x = λa.x with a fresh. Check F (K x) =β K (G x) at
  free x. Then K sends fixed points of G to fixed points of F and
  is injective on classes, since applying to the identity recovers x.
- **Rotation.** For closed P and B, check F x =β B (P x) and
  G x =β P (B x) at free x. Then B sends fixed points of G to fixed
  points of F. P recovers the original fixed point up to β. No global
  inverse is assumed. Both transfers work by substitution for every
  closed fixed point, including unsolvable terms.

### Which tests are needed

First take the 1,317 auxiliary certificates. Here is their disjoint split.
Columns specify the steps from the source to the tested operator.

| Counting test | Source | Rotation | Rotation then K | Rotation then K twice |
| --- | ---: | ---: | ---: | ---: |
| [INJ](abstraction-valued-selfcalls.md) | 472 | 0 | 0 | 0 |
| [WIT](witness-flow.md) | 603 | 5 | 0 | 0 |
| [BT](binding-time-witness.md) | 46 | 3 | 0 | 0 |
| [NEED with BT](need-of-z.md) | 29 | 0 | 0 | 0 |
| [First head](../research/claims/C002.md) | 0 | 29 | 0 | 0 |
| [ZERO](divergent-selfcalls.md) | 0 | 100 | 5 | 0 |
| [CYCLE](abstraction-valued-selfcalls.md) | 0 | 15 | 8 | 2 |
| Total | 1,150 | 152 | 13 | 2 |

For the 167 transferred results the script checks the open equations
by positive reductions, using the self-call and vacuous-binder scripts
to propose targets. Each rotation uses a closed P obtained by abstracting
a call in the source body. The script checks the final counting test
on a closed abstraction. All 29 uses of BT under need here are on the
original normal F with an explicit NEED certificate. Separately, all ten
direct redex cases marked INJ or WIT pass WIT on F itself.
[Theorem WIT](witness-flow.md#theorem-wit) allows internal redexes.

For C002 a second reducer reached a head normal form with the first
binder at the head on all 29 targets. For the 25 CYCLE witnesses it
repeated the development to the cycle and through a positive period.
The repeated term must still use the free input and cannot begin with an
abstraction. For the 105 ZERO witnesses it checked the exact looping
prefix with all operands, including at least one weak head step in the
loop. It looked for a reading again with at most four moves. Only
variables opened earlier can act as local heads. The final reading must
loop at Ω and reach an abstraction at K(K(I₀)), where I₀ is the identity.
The checks use the [original bounds](../experiments/small-census/selfcall.py)
and a spine reducer. A bare loop with no reading cannot pass.

Next take 220 [template certificates](template-iterates.md) that also
passed all four levels of the bounded check. The theorem about symbolic
templates is needed. Four successful levels alone do not give INF.

That leaves 57. For 48 the table gives short chains in prefix syntax.
An entry rotate(P,B)=G names both maps and the target. K=G names just
the target. These witnesses are checked by two reducers at 80 steps and
500 nodes per side. There are 31 K steps ending at Guard.Safe, 15 rotations
ending at the first-head test, one rotation ending at Guard.Safe and
one K followed by a rotation ending at the first-head test. The two
end tests are those of the operator audit. Both K and rotation preserve
the lower bound of infinitely many classes. These checks supply their
own evidence even where the baseline used VCALL with recursive targets.

### The other nine

Each of these nine has a template certificate with incomplete bounded
replay and no auxiliary certificate. Here are proofs without templates.
Use the notation of the 54 normal cases.

**Eight rows labelled W.** Say g satisfies W if for every inert a,

    g a is inert and has N,       g (K a) is inert.

The variable w satisfies W. In each row F g y has head y with at least
one argument. So F g (K a) is inert for inert a, since the first
argument to K a is discarded and a stays inert on any further arguments.
For y inert the body is checked to have I and N under the assumption W
on g. This suffices for W on F g. Applying to a fresh variable then gives
N(F g), and induction gives need. All eight pass the flow check.

The checker marks a term as inert, inert with N, or a vacuous binder
around an inert term, using only the implications below. Missing marks
give no information.

- The variable y is inert. A vacuous binder around an inert term is
  recognized by checking absence of its variable and the body mark.
- Applying such a binder gives an inert term. Applying g uses W.
- Applying an inert term keeps it inert. If either it or its argument
  has N, the application has N because the root cannot contract.

In particular W gives no N for g (K a). The erasing control
λx y.y (x (K y)) would be accepted if that rule were added. It is
rejected, as are all 148,065 normal ONE controls.

**Row labelled triple.** Here F = λx y.y (x (K y) (y (x x))).
Put Dₙ = Gₙ Gₙ. We prove Dₙ inert with N and N(Gₙ). For n = 0 this
is immediate. G₁ reduces to H₁ = λy.y (w (K y) (y (w w))), normal with w.
Then H₁ H₁ reduces to H₁ M for M = w (K H₁) (H₁ (w w)), and H₁ M has
a reduct headed by w. For n ≥ 2, Gₙ₋₁ (K y) reduces to y, hence

    Gₙ →* H = λy.y (y (y Dₙ₋₁)).

The inductive N(Dₙ₋₁) gives N(H). For every inert a, H a reduces to
a (a (a Dₙ₋₁)), inert with N. Now H H reduces to H (H (H Dₙ₋₁)).
Since Dₙ₋₁ is inert by induction, three applications of the preceding
fact give inertness and N of Dₙ. The binder test of the 54 normal cases
applies, giving INF. This finishes the disjoint partition.

## A separate check on every ONE

Let w be fresh, and let I₀ be the identity operator. If Fᵏ w has a reduct U
without w, then U is closed and Fᵏ X =β U for every closed X by substitution.
In particular F U =β F (Fᵏ I₀) = Fᵏ (F I₀) =β U. Every closed fixed point
X satisfies X =β Fᵏ X =β U. Conversely, if Fᵏ w =β Fᵏ I₀, confluence
gives a reduct without w. Loss at one power implies loss at every later
power. A normal form containing w excludes loss at that power.

[powers14.py](../experiments/census14-dec19/powers14.py) gives positive
loss checks on all 941,846 proposed ONE rows, without using any INF lemma.
For a transfer check the normal target once and count with multiplicity.
Congruence and confluence preserve loss in both directions. Start with w.
At each power apply the operator to the previous normal form and reduce
leftmost outermost, up to 400 steps and 4,000 nodes. Stop at the first
reduct without w. For 26 direct operators the first search stopped early.
One to three original complete developments already lose w at power one.
The other cases all use leftmost reduction. These are the least positive
powers, since each earlier one has a checked normal form containing w.

| Domain | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Normal | 138,606 | 8,506 | 821 | 115 | 17 |
| Redex, transferred | 782,299 | 9,550 | 572 | 0 | 0 |
| Redex, direct | 1,342 | 17 | 1 | 0 | 0 |
| All | 922,247 | 18,073 | 1,394 | 115 | 17 |

Thus for these operators the fifth power suffices. It is necessary for
[17 of them](../results/census14-dec19/fifth-power.tsv). Conditional on the
other verdicts, among size-14 operators **ONE iff F⁵ w =β F⁵ I₀**. No
converse from a failure to find erasure is used to count fixed classes.

I also tried to refute every INF entry by finding loss through power five,
with 24 steps and 120 nodes per power. No conflict appeared. Counted with
transfer multiplicities, 1,218,850 runs retained w in five normal forms
and 463,849 reached a limit or repeated a term. The latter are UNKNOWN
in this check. Neither observation establishes INF. A separate check of
the simple audit labels first failed on LALA1A00LLLA22 because it read
the head of a term with a redex before reducing it. Checking the head
normal form repaired this check. The source verdict and all counts stayed
the same. I regenerated the power tables after the change.

## Further checks

[stress14.py](../experiments/census14-dec19/stress14.py) recomputed the
least power on the 148,065 normal ONE rows, 4,844 distinct ONE targets
and 1,360 direct ONE rows. For leftmost reduction it uses a spine walker,
a different substitution and a set of free variables computed by positions.
For the 26 direct development witnesses it uses the bounded developer.
All powers agreed. The transfer equalities were checked separately.

Replacing x by the second bound variable in each of the 54 last normal
bodies produces 54 constant variants. They all lose the input at power one.
The argument predicates reject all 54. On the 29 rows that need further
equations, the original reduction targets also reject the variants.
Controls cover capture, an incorrect loss record, switched inputs,
a binary head and a constant that passes the binder test but lacks need.

On those original 54, breadth-first search tested up to 400 reducts of
D D p of size at most 220, including the starting term, and up to 120
reducts of size at most 180 for each of Fⁿ w, n = 1,…,5. Among 21,600
and 22,211 visited terms respectively there was no loss. The first
search also found no Ω in operator position on the 51 flow successes,
and no forbidden binder head on the other three. These are bounded
attempts at falsification. Absence of a counterexample is UNKNOWN.

### A second TAG-N verifier

[verify_tags14.py](../experiments/census14-dec19/verify_tags14.py) accepts
the proposed list of claims, ignoring the derivations and proposed leaves.
It checks for a root and verifies every base and step anew using the
operator audit syntax and substitution. It opens head binders with fresh
inert variables and matches claims by a bijection of inert names. For an
opaque head g, only an H claim may cover a proper prefix of its arguments.
At the other inert heads only N can pass to an operand. At w both goals
hold. An operand may be replaced by a normal form reached within 200 steps
and 300 nodes. The head search uses at most 600 steps and 500 nodes,
descending through at most six inert heads. Failure to find a derivation
invalidates this check on the row.

The program constructs D D p from the prefix term and uses the proposed
flow sets. It reconstructs the syntax, bound occurrences and child indices,
checks reflexivity and every result and substitution inclusion, then tests
the possible δ and Ω positions from those sets. Any solution of the
inclusions suffices by the flow invariant. This is a different implementation
of the certificate checks with the same mathematical hypotheses.
It does not independently establish soundness of the rules.

All 399,224 normal TAG-N successes passed, including the 9,838 without a
simple audit result. The checks also passed on 94 distinct transfer targets
and 2,919 direct operators, 14 of which used TAG-N as first verdict.
Additionally, the need side passed for the 125 first-pass flow refusals
with NEED and the 29 auxiliary NEED cases. The flow side passed for the
51 hand cases, three wrapped redexes and eight W cases. These counts
overlap. Of 402,391 claim sets checked, 402,097 had two claims, 280 had
three and 14 had four.

The identity control initially failed because the new verifier shifted
the free substitution by the index of g. I fixed the substitution and
added checks at top level and under a binder. Negative controls reject
a non-bijective renaming, illegal prefixes, missing base or root evidence,
a dropped flow inclusion and the Ω examples. The original table was
unchanged.

### Source checks and deliberate faults

[cross14.py](../experiments/census14-dec19/cross14.py) ran all six
[CROSS tests](../experiments/small-census/redexes13.py) on the original
792,421 transferred ONE terms. None returned INF. The direct search
for the least power on each source also matched the target, with
782,299 at one, 9,550 at two and 572 at three. The head, inertness and
cycle mutations caused false positives on raw ordinals 244, 263 and
2,520,996 respectively. These deliberate errors were confined to the
test process.

The default examples and mutation commands for the seven upstream
scripts below returned PASS. They report 38 caught mutations and 12
without a control. The latter are gaps in mutation coverage. They do
not establish correctness. No check here changes the status of an
upstream result.

## Final commands

Continue after the baseline commands. Run from the repository root.
[final14.py](../experiments/census14-dec19/final14.py) checks the joins,
including reconstructing the baseline digest with precisely the 54 rows
reverted to UNKNOWN. The final digest uses the same columns as the baseline.
The second digest appends the loss index and method from the power check.
For INF, −1 means five retained inputs and 0 means UNKNOWN in that check.
The manifest covers the 227 large local tables. A resumed run verifies
each saved hash. Only a fresh run recomputes each shard.

```sh
python3.12 -B "$e/arrows14.py" "$d"
python3.12 -B "$e/last14.py" "$r" "$r/normal-last.tsv"
python3.12 -B "$e/powers14.py" "$d" "$r"
python3.12 -B "$e/final14.py" "$d" "$r"
python3.12 -B "$e/stress14.py" "$d" "$r"
python3.12 -B "$e/supplement14.py" "$d" "$r/supplement.tsv"
cp "$d/flow.tsv" "$r/flow.tsv"
python3.12 -B "$e/cross14.py" "$d"
python3.12 -B "$e/verify_tags14.py" "$d" "$r"
shasum -a 256 "$e"/*.py experiments/operator-audit/*.py experiments/small-census/*.py experiments/unreadable-cycles/returns.py | LC_ALL=C sort -k2 > "$r/sources.sha256"
(cd "$d" && shasum -a 256 -c "$r/shards.sha256")
diff -ru results/census14-dec19 "$r"
# Optional, after extracting the pinned trees.py as above
python3.12 -B "$e/overlap14.py" "$d" "$d/trees.py" "$d/flow.tsv" --last "$r/normal-last.tsv"
```

**Next question.** Do the reduction-closed grammars in §2 and the
nested inductions in §3 withstand independent review, especially the
two vacuous binders on 52 and 54? The review should also check each
imported counting lemma where it first supplies a verdict. Coverage
alone cannot validate a counting lemma.
