# First two tests of unbounded late service

[Final review](late.md) · [Current proof](../../notes/commands28/late.md)

These are the initial records. The failed imports were repaired and replayed as WalkOnly. BoundTail and OneHard check the two original logical tests. The replacement for tag avoidance below uses failure of service and is proved separately in LateFamily.

# Late-obstruction attack

## Question

Can the strongest useful form of the arbitrarily-late hard-endpoint condition
be false?  In particular, can a genuine finite C021 head (even a singleton
fixed-class example) have only finitely many difficult raw endpoints in the
class of one protected tag `X(t)`, while an unbounded price printer handles all
other comparisons and one explicit early link handles this tag?

## Starting facts and assumptions

The pinned `MissingTag` stdin source is accepted by Lean.  Under its `Frame`
hypothesis it proves: if `F` is finite, then every closed tag `t` has at least
one endpoint `y` in `End c` with `Beta (X F t) y` and `not easy F t y`; the
endpoint can additionally be chosen fixed, and every zero-round descendant of
it remains difficult.  It does not prove that these descendants are distinct,
that their prices are unbounded, or that one fixed `t` supplies an infinite
family of raw endpoints.

The attack will keep the `Frame`/C021 hypotheses visible.  A hypothetical
counterexample must respect `easy` as a complete zero-round left comparison,
not merely contain an early free prefix.  A tag-changing construction is a
separate variant: it may choose `t_n` depending on the bound, but cannot be
silently treated as one fixed tag.

## First falsification tests

1. Try to make one explicit `X(t)` endpoint easy by adding a direct link or a
   finite wrapper under a lambda.  Check whether the protected root still
   forces a paid step.
2. Try a finite hard set and a printer whose later comparisons avoid that set.
   Check whether `Frame`, `peel`, or `hard` yields a new hard endpoint, rather
   than only a new spelling of the same beta-class.
3. Check whether zero-round closure can be finite or cyclic in principle; this
   is the exact gap between the formal `triggers` theorem and an unbounded raw
   endpoint claim.
4. Let the protected tag change with the index bound and test whether the
   fixed-tag descent still gives any uniform lower bound.

## Stop condition and evidence

Stop at a concrete C021 counterexample, a proof of the required infinitude, or
five failures at the same obstacle.  Preserve exact Lean commands and hashes.
The final note will state result, evidence, confidence, limitations, and the
single next question without private filesystem paths.

---

# Verdict: late-obstruction attack

## Result

**No real finite C021 counterexample was found.  The arbitrarily-late
condition is still unproved, however.**  The strongest checked result is only
one difficult endpoint for each fixed protected tag, plus closure of that
difficulty under zero-round descendants.  It does not imply infinitely many
raw endpoints, pairwise inequivalent endpoints, or an unbounded price.

The direct early-link idea does not bypass the protected root.  In `toll`, if
both children of a `W` application are in the protected tag class, its gate is
forced to `true`; therefore an explicit link to `X(t)` cannot make the root
comparison a free (`0`-round) comparison.  `peel` then lowers any positive
comparison index, but its infinite-descent conclusion requires `Local`, i.e.
that *every* matching endpoint is easy.  It does not rule out a finite set of
hard exceptions.

## Five hostile probes

1. **One explicit `X(t)` link.**  Blocked by `toll`; a link changes endpoint
   membership, not the protected gate or the first paid root step.
2. **A finite wrapper under a lambda.**  If a wrapper gives a zero-round path
   to an easy spelling, `delivery` pulls easiness back to the wrapper.  If the
   original spelling is hard, `triggers` propagates hardness to every
   zero-round descendant.  This cannot turn one hard witness into a free one.
3. **A finite exceptional hard set plus a printer for all other endpoints.**
   No contradiction was obtained.  `Hit` is searchable and beta-saturated,
   but `Trouble = Hit ∧ ¬ easy` is not supplied as a searchable saturated
   predicate.  `room`/`off` can avoid all hits after a miss; they do not avoid
   all but a prescribed finite hard set.  This is the tightest current
   obstacle.
4. **Finite zero-round closure.**  No theorem makes the zero-round descendants
   of the `triggers` witness distinct or cofinal in price.  C021's arbitrary
   parameters also have no general theorem making all `entry c k`/`twice c k`
   representatives pairwise beta-inequivalent.  Thus an endpoint with a
   finite zero-round closure is not excluded by the checked interface.
5. **Changing the tag with the index bound.**  The formal result has the shape
   `∀ t, ∃ y, hard(t,y)`, not a uniform fixed-tag statement.  A tag sequence
   `t_n` therefore supplies only `∀ n, ∃ t,y`; it gives no fixed `t` with
   unbounded endpoints.  Lean quantifier controls confirm this gap: a relation
   with one hard witness per tag, or a relation whose tag is exactly `n`,
   satisfies the moving-witness form while having no fixed-tag unbounded
   family.  These are abstract controls, not lambda-calculus counterexamples.

## Checked evidence

- `MissingTag.src` (SHA-256
  `d32f5da854cb48db3942537437f542b81813e69e21de3efd21f614b06af99f9b`)
  passed Lean stdin with `LEAN_NUM_THREADS=1`, `-DwarningAsError=true`, and
  `-j1`; its log hash is
  `ccdd052c0f42fc476240791e41f3c7a9d1ffb9ebfe09bb4d83b9621c4b4f740d`.
- An appended independent readback replayed `triggers` and the two abstract
  quantifier controls under the same Lean settings; it passed with the same
  log hash.
- An attempted import of the related `JoinCost.Average` theorem was **not
  run** because the pinned tree lacks the required `JoinCost/Ends.olean`.
  The source theorem was read, but it uses the different `Walk` predicate and
  cannot be silently transferred to `easy`.

## Implication

The finite-hard-set escape remains an open subproblem, not a falsified claim.
To close it one needs either (a) a searchable/saturated finite-exception
diagonal, or (b) a direct persistence lemma producing distinct or
price-unbounded hard endpoints from one `triggers` witness.  The current
`MissingTag` interface supplies neither.

---

# Late-return audit plan

## Question

For the actual `Trap28` terms

```text
W(F,t) = lambda x. x S (box t) (box (fuel F)) (box ar) (box br) (x x)
X(F,t) = W(F,t) W(F,t),
```

and the semantic `Trap28.Gate`, does finiteness of `F` force, for every
protected tag `t` and every index bound `N`, a raw endpoint
`entry(c,k)` or `twice(c,k)` with `k >= N`, beta-equivalent to `X(F,t)` and
with no zero-round (`easy`) fixedness comparison?  Also test the weaker claim
where the tag may depend on `N`.

## First falsifier and stop rule

First try to derive the statement from `both`, `required`, `triggers`,
`Frame.project`, and `hard`, explicitly checking the branch `z = y` for an
own spelling `y = X(F,t)`.  If this only yields one endpoint, try a finite
hard set, proper-prefix projection, and repeated free exposure.  The first
possible disproof is a finite hard set closed under those corollaries but with
all later raw endpoints easy; a genuine lambda installation would be needed
to refute the claim itself.  Stop after a proof, a real counterexample, or
five failures at the same finite-set obstruction.

## Evidence required

Keep the exact `MissingTag.src` input and SHA, record any Lean stdin theorem
and output, and distinguish the proved one-hard-endpoint result from any
late-index conjecture.  Do not alter the repository or the prior `zerogate`
reports.

---

# Trap28 late-return audit

## Scope and verdict

This audits the active J28 question: for the actual `Trap28.W`, `X(F,t)`,
and semantic `Trap28.Gate`, does finite fixed-point count force difficult raw
endpoints at arbitrarily large C021 indices for each protected tag `t`?  It
also checks the weaker statement in which the tag may depend on the index
bound.

**Verdict: UNKNOWN for arbitrarily late endpoints.**  The final corollaries
prove one hard raw endpoint for every `t` under `¬ Infinite F`, but neither
the source nor the C021 projection gives an index lower bound.  I found no
real lambda counterexample, but the missing tail projection is a genuine
logical gap rather than a cosmetic omission.

The checked input is `MissingTag.src`, SHA-256
`d32f5da854cb48db3942537437f542b81813e69e21de3efd21f614b06af99f9b`.
The pinned stdin replay, with `controls.lean` appended, passed:

```text
cd formal
export LEAN_NUM_THREADS=2
lake env lean -DwarningAsError=true -j1 --stdin < MissingTag-plus-controls.src
```

Exit status was 0 with no error or sorry diagnostics.  No repository or
public files were changed; all material here is private scratch.

## What is proved

For either literal presentation

```text
F = classifier c  or  F = coat (classifier c),
```

`plain`/`rigid` give `Frame F (End c)`.  Therefore `required` specializes to

```text
not Infinite F -> forall t, exists y,
  End c y /\\ Beta (X F t) y /\\ not easy F t y.
```

This is the exact one-hard-endpoint result.  `easy` is `Compare 0 y (F y)`
under the protected gate.  `delivery` proves continued exposure only in the
correct directional sense:

```text
Rounds 0 y z -> not easy F t y -> not easy F t z.
```

Thus a hard endpoint remains hard along every zero-cost residual path, and
`triggers` records this closure explicitly.

The own-spelling concern is also settled, with an important distinction.  If
all *raw* endpoints in `End c` contacting `X(F,t)` are easy, then `Local`
holds and `twoHeads` yields `Infinite F`, even though `hard` says the own
spelling `X(F,t)` itself is not easy.  `Frame.project` deliberately allows
the `z = y` branch for this own spelling.  This handles `X(F,t)` when it is
not literally an `End c` term.  If `X(F,t)` itself is also a listed raw term,
then it belongs to `End c` and can be the exceptional hard raw endpoint; the
existing `Local`/`twoHeads` argument does not remove that case.

## Five probes

1. **Direct corollary — PASS, but only one endpoint.** `required` and
   `troubleIff` give the one-hard-endpoint statement above.  They quantify
   over `t`, not over a C021 index bound.

2. **Own comparison — PASS for a non-raw own spelling.** If every listed
   endpoint is easy, the Lean control `audit_own_not_obstruction` derives
   `Infinite F`; a hard `X(F,t)` alone cannot defeat `Local`.  A literal
   collision `X(F,t) = entry/twice` remains inside the raw exception set.

3. **Continued exposure — PASS only along free paths.** `audit_hard_continues`
   is a direct contrapositive of `delivery`.  Beta equivalence alone does
   not give a zero-round path, so this does not transfer hardness from one
   arbitrary spelling of an endpoint to another.

4. **Tail-frame attempt — BLOCKED.** Define the tail
   `TailEnd(c,N,y)` by `exists k >= N, y = entry c k or y = twice c k`.
   A generic control proves that `Search (Hit F B)` plus `Frame F B` plus
   `Local F B t` implies `Outside F B`, hence `Infinite F`.  But the actual
   `MeterProject.project` only returns `z = y or End c z`; it has no theorem
   that the returned endpoint remains in `TailEnd(c,N)`.  Proper-prefix
   recursion in `project` can introduce an arbitrary list index.

5. **Tag-depending-on-bound attempt — conditional breakthrough.** The
   control `audit_index_dependent` proves: if, for a given `N`, some `t_N`
   avoids every prefix endpoint below `N`, and every endpoint at index at
   least `N` is easy for `t_N`, then `Local F (End c) t_N` and `twoHeads`
   force `Infinite F`.  The missing premise is prefix avoidance.  `detects`
   only reflects beta equality from `W(F,u)` to `W(F,v)`; there is no theorem
   that the larger `X(F,t)` family avoids an arbitrary finite set of raw
   endpoint classes.  Proving that would be an injectivity/collision result
   close to the global finite-count problem.

## Why reindexing does not repair it

Replacing `c` by the tail data `skip c N` makes its `End` exactly the raw
tail, but also changes `classifier c` (and therefore the actual `F` and the
protected `W`).  Applying `both` to `skip c N` would silently change the
installation and the gate, which is disallowed here.  No beta equality
between the two classifiers is supplied by the C021 declarations.

## Handoff

The usable result is therefore:

* finite `F` forces at least one hard `End c` spelling per protected `t`;
* a hard own spelling outside `End c` is harmless because `z = y` is already
  accounted for by `Frame.project`;
* hardness persists through continued free exposure;
* arbitrarily late hardness requires a new tail-preserving projection lemma,
  or a prefix-avoidance/injectivity theorem for `t_N`.

The old `zerogate` reports and the pinned Trap28 checks are preserved
unchanged.  The new Lean controls and exact check summary are in
`controls.lean` and `controls.out`.

```text
Input: pinned private MissingTag.src (SHA-256 d32f5da854cb48db3942537437f542b81813e69e21de3efd21f614b06af99f9b9)
Append: controls.lean
Command: cd formal && LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true -j1 --stdin < MissingTag-plus-controls.src
Result: PASS, exit 0; no errors or sorry diagnostics.

Verified consequences:
- finite F plus either literal presentation implies one hard raw endpoint for every protected t;
- if every raw endpoint contacting X(F,t) is easy, then Local holds and twoHeads implies Infinite F;
- therefore X(F,t) itself being hard is not an obstruction when it is only the non-raw spelling.

Generic conditional check (also PASS, exit 0): if a tail predicate B has both
`Search (Hit F B)` and a `Frame F B`, then `Local F B t` implies `Outside F B`
and hence `Infinite F`.  The actual source does not provide the required
tail Frame: `MeterProject.project` returns `z = y` or an arbitrary `End c z`,
with no lower bound on the endpoint index.

T-dependent index-bound check (PASS, exit 0): if a tag t_N avoids every
prefix endpoint below N and every endpoint at index >= N is easy for t_N,
then `Local F (End c) t_N` and `twoHeads` imply `Infinite F`. The source
does not prove the prefix-avoidance premise (nor a beta-injectivity result
that would supply it).

Free-exposure check (PASS, exit 0): `Rounds 0 y z` and `not easy F t y`
imply `not easy F t z` by contrapositive `delivery`.
```
