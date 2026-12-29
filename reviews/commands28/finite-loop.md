# From a raw head to the full proof

28 December 2026 · [Read the disposition first](finite.md) · [Lean inputs](../../notes/commands28/finite-replay.md). The following are dated working notes. Local filenames identify the original trials. Where a claim changed, see the disposition above.

# Raw specialized `Loops` audit

Date: 2026-12-28

## Target

Formalize the literal specialized raw-head interface needed by the ordinary
exterior argument. A head is intended to have the form

```text
Y K i U
K = λf x u v. f i₁ P₀ (f i₂ u T₀ v)
```

where `i₁`, `P₀`, `i₂`, and `T₀` are arbitrary terms depending on `x` and the
outer context but not on `f`, `u`, or `v`. After the three supplied arguments,
the expected decomposition is

```text
g = Y K (i₁[x := i]) (P₀[x := i])
m = Y K (i₂[x := i]) U
v = T₀[x := i].
```

## Result

**Head opening: PASS. Exact `Loops` decomposition: PENDING.**

The private append defines `liftX`, `body`, `K`, `RawHead`, and `postBody`.
The theorem `kPath` compiles strictly for arbitrary context type `A`, arbitrary
`f i u : T A`, and arbitrary `i₁ p₀ i₂ t₀ : T (Option A)`:

```lean
theorem kPath ... :
  Path (K i₁ p₀ i₂ t₀ ·ₗ f ·ₗ i ·ₗ u)
    (lam (postBody f i u i₁ p₀ i₂ t₀))
```

It uses exactly the three head contractions (`.left (.left .root)`,
`.left .root`, `.root`) and no stronger hypothesis on the fillings.

The follow-up theorem `postBody_apply` was not completed. Its required slice
identity is mathematically the expected one, but the current de Bruijn
normalization leaves the composed substitution map around
`ren some (ren some i)` rather than reducing definitionally to `plug i`.
Repeated strict attempts were stopped after the parent requested no further
retries. This is an arithmetic/proof-engineering gap, not a counterexample to
the decomposition.

## Evidence

Pinned source copied from `lead/Positive.src`:

```text
SHA-256: 0996e82bb6257803e36e2189d7aa3f350cfe4ef57e47d7b48186a2cf7fb05423
```

Successful private source (the append through `kPath`, with the unfinished
slice theorem removed):

```text
rawloops/RawLoops-kPath.src
SHA-256: 30418ec655b3f66a41e4f86e30143d46fe6f60d9a42a94ece867bac28133abca
```

Command:

```text
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true -j1 \
  rawloops/RawLoops-kPath.src
```

Result: exit 0. The output contains only the inherited `#print axioms`
diagnostics from the copied `Positive.src`; no error or warning is emitted for
the new definitions or `kPath`.

The full attempted source remains in `rawloops/RawLoops.src` and the strict
diagnostics are preserved in `RawLoops-1.log` through `RawLoops-14.log`.
The latest failed source hash is:

```text
RawLoops.src: b3c3885d0544974ec2d43f6c5f1e5973ca01c895cff0349621e2104f33e7b0f6
RawLoops-14.log: 7ffc8f1d797771dd490d8623c07a8043f8929820a4bfed2d5927fda66f29bfd2
```

## Precise remaining proof obligation

Prove, for every `z : T (Option A)`,

```lean
sub (plug r)
  (sub (up (plug u))
    (sub (up (up (plug i)))
      (sub (up (up (up (plug f)))) (liftX z))))
= sub (plug i) z
```

Then `postBody_apply` reduces by the `body` definition and this slice lemma,
giving the desired `g`, `m`, and `v`; `RawHead` immediately supplies the
specialized `Loops` proof. No public/repository files or GitHub state were
changed.

---

# Exterior.src audit

Date: 2026-12-28

## Verdict

**PASS for the stated formal `Exterior` condition; no remaining mathematical
gap was found in the new raw construction.** The previous typed/rank blueprint
is no longer needed for this C021 proof. `Exterior.src` replaces it with a raw
syntax invariant (`Core`), a residual/tail invariant (`Small` and `Tape`), and
explicit `Follow`/`Face` bookkeeping.

This is a local result on the supplied `Exterior.src`, not yet a result on
repository `main` or a proof for arbitrary future classifiers. The final
`unboundedRaw` theorem still has the same explicit `Listable` and `Program`
hypotheses as the surrounding development; this audit does not claim that a
machine worker has been constructed from those hypotheses.

## Replay

Input:

```text
lead/Exterior.src
SHA-256: 440581cc616bfe8a6015456b0728df8ee772d027e6b93ffd2c50eb58b6d1155f
```

Command:

```text
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true -j1 \
  lead/Exterior.src
```

Result: `EXIT:0`. The complete output is in
`rawloops/Exterior-strict.log`. The final declarations report only the
expected inherited logical axioms (`propext`, `Quot.sound`, and where the
surrounding finiteness argument uses it, `Classical.choice`); there are no
`sorry`/`admit` placeholders in the appended construction.

## Closure of the earlier concerns

### Raw syntax and arbitrary fillings

`RawLoops.liftX`, `sliceK`, and `Core.step` (lines 6995--7316) handle arbitrary
terms in the four `x`-dependent fields. The proof does not assign types to the
payloads as an erasure argument. `sliceK` explicitly pulls every Pulse through
the raw lift, and `Core.step` reconstructs the exact `K` shape after an
arbitrary allowed Pulse. This closes the earlier “ground types are not an
untyped invariant” objection.

### Exact head opening and `Loops`

`RawLoops.postBody_apply` is now proved. `finish` (lines 7477--7491) gives both
the exact `Turn` equation and `Loops (RawHead)`. Its second component quantifies
over every raw filling and chooses

```text
g = f · (i₁[x:=i]) · (P₀[x:=i])
m = f · (i₂[x:=i]) · u
v = T₀[x:=i]
```

with both `g` and `m` re-entering `RawHead`. No fixedness or normal-form
assumption is smuggled into this decomposition.

### Replacement for rank residuals and completion

The proof no longer needs positive Y-ranks or a common erased normal form.
`Small` (lines 7145--7176) is a direct no-long invariant under arbitrary
non-false rounds; `Tape` and `tapeBound` (lines 7229--7270) propagate it through
all hidden `none` rounds and all paid `some true` rounds. `Core.step` and
`Follow.step` explicitly handle arbitrary Pulse residuals. Thus the previous
rank-residual and completion objections are discharged by a different raw
induction rather than by an unproved erasure theorem.

### No budget loss

The budget path is exact at every critical boundary:

* `Track.step` appends `mark b []`, so `none` contributes zero and `some true`
  contributes exactly one recorded round; false rounds are retained as false
  and rejected by `Last`.
* `paidPath` (lines 7383--7389) maps each `Directed.Budget.Rounds` round to
  exactly one `Pulse (some true)` round; it does not shorten the budget.
* `Follow.step` updates the width with `hop`, and `bound.move`/`bound.more`
  provide only an upper bound on the resulting finite width.
* `gather` (lines 7620--7627) uses `Last p s` directly and lifts from the exact
  word length to `bound p 1`; the extra width is permitted by `Follow.up` and
  does not alter the original round word.

Therefore the `Complete` proof does not silently spend an additional paid
round. Structural `Red` steps after a Pulse are on the unrestricted comparison
arm and are not counted as rounds.

### Universal ceiling

`frontCeiling` (lines 7541--7550) handles every `r`-round directed advance,
converts it to exactly `r` paid rounds, and applies `Face.chain`. The chosen
bound `p+j+2*r+1` is an overestimate accepted by `Ceiling`; no exact-length
claim is required. `Face.short` uses `Small` to rule out `Long` at that bound.
The terminal raw Y is therefore not being counted as an inert permanent cell.

### Pattern and Complete assembly

`pathPattern` (lines 7552--7572) is an explicit induction on the finite follow
width. The `false` branch uses `Pattern.cell`; the `true` branch uses
`Pattern.front`, `frontGrowth`, and `frontCeiling`, with `Label` at the selected
payload. `exteriorAll` (lines 7697--7703) supplies `Complete` for every
`Beta u t`, every `Last p s`, and every endpoint of the corresponding `Rounds`.
The payload is carried by `Track.label`; no endpoint-dependent skeleton is
chosen after the reduction.

## Quantifier and assumption audit

* `exteriorAll (c) (F)` is quantified over arbitrary `Stages.Data c`, arbitrary
  closed `F`, and every natural budget `p`.
* `Complete` is discharged with the exact approved quantifiers: `Beta u t`, an
  arbitrary `Last p s`, an arbitrary endpoint `z`, and a full `Rounds s`
  derivation from `item c 0 (X F u)`.
* The target typeclass is not an accidental extra hypothesis of `exteriorAll`:
  the theorem is marked `omit e`, and the actual `protect F t` instance is
  installed locally at the points where `Pulse` gate reasoning is needed.
* `Turn A` and `Loops (RawHead)` are proved for arbitrary contexts `A`; the
  actual C021 instance is then obtained through `Core.raw` and `formB`.
* `unboundedRaw` remains conditional on `Listable` and `Program`, as intended;
  `Exterior` itself does not depend on either.

## Conclusion on the old typed-rank argument

For the actual C021 `Exterior` target, the typed rank/erasure argument is
superseded and should not be treated as a remaining proof obligation. The raw
proof is stronger in the relevant direction: it handles untyped arbitrary
fields, arbitrary non-false Pulse residuals, hidden free rounds, and the exact
`Last` budget interface directly. Keep the old rank notes as historical
motivation only; do not combine them into the proof claim or use their bounded
scripts as evidence for this now-verified raw construction.
