# Independent test of the prefix argument

[Final review](late.md) · [Current proof](../../notes/commands28/late.md)

Historical review in its original order, with paths made portable. The finite abstract challenge is withdrawn for actual terms. Use UPath to repeat the marked path test. For a statement about every given selection record, see everySchedule in TraceTags.

# LateFamily hostile review plan

## Claim under test

For the actual Trap28 installation, assume every tag is served by one fixed
finite raw prefix.  Test whether this really forces one prefix endpoint to
serve every tag and whether each finite fixedness diagram of that endpoint
contains a single redex whose two children are jointly instantiable, by a
common closing substitution, to `W(F,t)` for every tag `t`.  If not, test the
claimed alternative that a single closed zero generates late hard endpoints
for all tags `g x`.

## Blind falsification before source review

First check the quantifier order abstractly: finite covers need not have one
universal member, and finite unions of tag-dependent redex sets need not have
one universal redex.  Then check whether actual Gate/Frame facts add the
missing all-or-none property.  Do not read `LateFamily.src` until this pass is
recorded.

## Source audit after the first verdict

Read `LateFamily.src` only after the blind pass.  Audit simultaneous search,
closed substitutions under binders, universality of a selected redex, and the
scope of `Thin` for ordinary sequential diagrams.  Check whether serialization
preserves the quantifier order or silently changes a finite parallel diagram.

Stop at a proof, a genuine lambda counterexample, or five failures at the
same premise.  Keep all checks and reports private; do not touch the repo or
the prior `latereturn` materials.

---

# Blind falsification before `LateFamily.src`

## First verdict

The claimed finite-prefix implication is **not valid from the stated
quantifiers alone**.  A finite cover by tag-dependent hard endpoints does not
imply a single endpoint serves every tag, and a finite union of tag-dependent
redex tests does not imply one universal redex.

## Two finite countermodels to the inference

Let the prefix contain two raw spellings `y0,y1`, and partition tags into two
nonempty classes `A,B`:

```text
Hard(t,y0) iff t in A
Hard(t,y1) iff t in B.
```

Then every tag is served by the fixed prefix, but neither endpoint serves all
tags.  Pigeonhole gives an endpoint serving infinitely many tags only when
the tag set is infinite; it does not give a universal endpoint.

Likewise, let one finite fixedness diagram have two candidate redexes `r0,r1`
with

```text
Can(r0,t) iff t in A
Can(r1,t) iff t in B.
```

Every tag has a paid step in the diagram, but no single redex is universal.
The extra conclusion needs an all-or-none lemma for `Can(r,t)`, not merely a
finite simultaneous search.

## Why actual Trap28 does not supply that lemma immediately

The semantic gate is target-indexed:

```text
Gate_t(b,m,n) := b = true or not (exists sigma,
  Beta (sigma m) (W(F,t)) and Beta (sigma n) (W(F,t))).
```

There is no established monotonicity saying that pairability for one tag is
pairability for every tag.  A fixed open pair can have rigid syntax, boxes or
closed constants, so its common-substitution set may depend on the target
tag.  `Gate.rename`, `Gate.subst`, and `Gate.keep` give residual stability for
one fixed target; they do not turn a tag-dependent family of pairability sets
into an all-or-none set.

Similarly, `required`/`troubleIff` give `forall t, exists y` in a finite prefix
only if that prefix assumption is supplied.  They do not commute the
quantifiers to `exists y, forall t`.

## The proposed zero alternative is not automatic

The existing `room`/`roomMap` route constructs a closed zero when a selected
set has a missed tag.  If a fixed prefix serves every tag, that premise is
false for the prefix: every `X(F,t)` hits it.  A new diagonal construction
would have to avoid the whole finite prefix while preserving the actual
`W`/`Gate` and fixedness diagrams.  No such construction follows from the
semantic Gate facts alone.

## Immediate hostile tests for the source audit

1. A simultaneous substitution must quantify over all free variables of the
   whole redex children, including variables under binders, and must close
   them without capture.  Testing each child independently is insufficient.
2. A universal redex must be fixed before choosing `t`; selecting a different
   redex after seeing `t` only proves `forall t, exists r`, not
   `exists r, forall t`.
3. If `Thin` is proved for ordinary sequential diagrams, check that it still
   covers the parallel `Rounds` diagrams used by `Gate`/`Compare`.  Serializing
   a parallel round can expose or consume a child in a different order and
   can change the charged/free bit.
4. A single zero `g` must force hard endpoints on every `g x` beyond one
   common bound, not merely on a subsequence or on tags that miss the finite
   prefix.  The proof must preserve closure and the actual fixedness path.
5. Any use of `skip c N`, a changed classifier, or a new protected target is
   outside this claim unless the source proves beta equivalence to the actual
   installation.

---

# Late-family audit (private)

## First verdict

The claim is sound for the *actual* Trap28/C021 semantics, with one required
qualification: “served” must mean the source's `Service` predicate (beta
contact plus `not easy`), not mere beta contact.  The source does not prove the
universal-redex reading as a named theorem, but it does prove the exact
finite-prefix dichotomy from which it follows.  I added an independent Lean
control that derives the missing universal-redex statement from `not Thin`.

The blind pre-source model in `blind.md` was a genuine countermodel to the
quantifier implication in isolation, but it does not instantiate the source's
`Sparse`/`Chain`/`serves` definitions.  After reading the source and checking
the control, I found no counterexample to the actual claim.

## Inputs and exact checks

- Issue claim: #150 comment `8155353832`.
- Source: `lead/LateFamily.src`.
- Source SHA-256: `2a781c23cbc6ae2574c38112abf3c32fabcf48450ad848bfef0f58e91262dcd0`.
- Main/base checked: `2d6fe3160a8816a06a16f183d0a870122a509a89`.
- Private control: `universal_control.lean`.
- Control SHA-256 after the passing run:
  `7e709badc7ea8c9a3cfc3de905e6cfb3688c5a3a5da6698485047e343ef45ca6`.

Command (strict, stdin, no repository edits):

```text
python3.12 -IB experiments/commands28/latechecks.py --extract UPath |
  (cd formal && LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true -j1 --stdin)
```

Result: `LEAN_STATUS:0`.  The control has no `sorry`, `admit`, or new axiom.
`sparseOfPar` has no axiomatic dependency; the path/control theorems use only
the existing `propext`, `Classical.choice`, and `Quot.sound` dependencies.

## What the source actually proves

The late suffix is under `FrontierResearch.Trap28.Call`, not the earlier
Meter28 namespace.  The actual gate is at source lines 1900--1903:

```text
Paired m n := ∃ σ, Beta (sub σ m) half ∧ Beta (sub σ n) half
Gate b m n := b = true ∨ ¬ Paired m n
```

The relevant source predicate is lines 3244--3245:

```text
serves F m n t := @Paired A (protect F t) m n
```

Thus a single closing substitution is used for both children; it may vary
with `t` and with the redex.  `servesSearch` (3251--3279) searches both sides
with the same environment code `e.env (l d)`.  In the positive direction,
`e.covers σ` supplies one `d` for the witness substitution, and both beta
comparisons are then checked.  It does not search for the negative complement.

The finite-prefix theorem is:

- `Thin` (3363) is a chain of `Sparse` steps from `y` to `z`, together with
  `Red (F y) z`.
- A `Sparse.root` (3342--3344) is allowed exactly when
  `¬ ∀ t, serves F (lam m) n t`.
- `thinIff` (3410--3416) identifies `Thin F y` with existence of a tag for
  which `easy F t y` holds.  `easy` is `Compare 0 y (F y)` (2821), so this is
  the zero/free comparison notion, not a vague beta-equivalence assertion.
- `Service` and `AllTags` (3428--3429) are
  `Beta (X F t) y ∧ ¬ easy F t y` and
  `(∀t, Beta (X F t) y) ∧ ¬ Thin F y`.
- `common` (3452--3458) proves
  `∀t, ∃y ∈ l, Service F y t` ⇒ `∃y ∈ l, AllTags F y`.
  Its simultaneous step is at `g ·ₗ F`; the same closed zero is applied to
  the whole finite list.  This is the requested “one raw spelling” result.

The actual late alternative is `eitherLate` (3511--3525).  For
`F = classifier c` or `coat (classifier c)` and `¬ Infinite F`, it gives either

```text
∃ y ∈ segment c k, AllTags F y
```

or one closed `g` with `Zero g`, beta-injective application, and
`∀x, Late c F k (g ·ₗ x)`.  `Late` (3494--3495) means a literal `entry c j` or
`twice c j` with `j ≥ k` satisfying `Service` for that tag.  Hence the second
case is one zero forcing a hard endpoint at every tag `g x` beyond the chosen
bound, with the index allowed to depend on `x`.

## Independent universal-redex control

The source leaves the phrase “every fixedness diagram has a universal redex”
implicit in `¬ Thin`.  `universal_control.lean` supplies the exact bridge.

`UPar F m n` marks a selected redex in one `Par` step.  Its `rootTop` case is
exactly `∀t, serves F (lam m) n t`; `app`, `lam`, `rootBody`, and `rootArg`
track a selected redex under contexts and simultaneous children.  The control
proves:

1. `sparseOfPar`: if a `Par` step has no selected universal redex, it is a
   `Sparse` step.
2. `redChainOr`: every finite `Red` path is either a `Chain` or contains a
   selected universal redex (`UPath`).
3. `universalOnEveryDiagram`: if `¬ Thin F y` and
   `Red y z` together with `Red (F y) z`, the left path contains a selected
   redex whose children serve every tag.
4. `universalOnCompare`: the same conclusion for every finite
   `Compare i y (F y)` diagram, because `Rounds` erases to `Red`.
5. `prefixUniversal`: combines `common` with the control, directly stating
   the one-prefix/one-spelling conclusion and the universal-redex property.

This closes the quantifier gap: the redex may depend on the diagram, and the
closing substitution may depend on `t`, but one redex occurrence in that
diagram is universal over all tags.  It also handles ordinary sequential
diagrams directly: each sequential beta step is a `Par` step with reflexive
context sides.  No serialization or cost-preserving conversion of a parallel
round is assumed.  For a genuinely simultaneous `Par` step, the control
recurses through both children and marks any selected nested redex, so it does
not silently inspect only the root.

## Limits and remaining implication

- `common` requires `Service`, not only `Beta (X F t) y`.  If “served” is
  intended to mean contact alone, the universal finite-prefix conclusion is
  not established by this source.  Under the finite-total hypothesis,
  `required` supplies hard `Service` witnesses, which is why `eitherLate`
  uses this stronger predicate.
- The source proves a late endpoint for each `g x`, not infinitely many late
  indices for one fixed tag and not a uniform index function.
- The source still does not solve TLCA 25: `eitherLate` is a necessary
  dichotomy, not a contradiction to finite totality.
- The universal-redex control is private and has not been added to the
  repository.  No repository, GitHub, automation, or public changes were made.
