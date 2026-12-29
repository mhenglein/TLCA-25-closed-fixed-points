[Back to the price review](price.md) · [Earlier question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8151771794) · [Replays](../../notes/commands28/price-replay.md)

The original inputs named forced-root and round-counterexample below are available as GuardRaw and GuardTrial. See [the strict versions](../../notes/commands28/GuardFirst.md) and [the copying test](../../notes/commands28/GuardBoth.md). This earlier route remains paused. Its open-generator comparison is unnecessary for the moving threshold.

# Diagguard plan — one-sided charge for the guarded `B`

## Question

For the proposed C021 installation, does the one off-diagonal entry
`r(A_z,z) -> b` support a valid *directed* round charge?  More precisely,
given `B = R R`, with `R` normal, `B -> G(B)` at the root and an open
precompilation `G(f) ->* Ω J_f(b)`, can every `n`-round parallel reduct `T`
of `B` that participates in a join with `A_B` or with
`Ω J_B(r(x,x))` be assigned either:

1. a common continuation that preserves the intended b-link, or
2. a concrete witness that the literal left `r(A_B,B)` field used fewer than
   `n` rounds?

The target is only this directed lemma.  It is not a proof of separation,
coverage of the A-row, or a result for C0.

## Assumptions to keep explicit

- `J_z` is the actual C021 list with parameter `z`; `A_z = Ω J_z(a)` and
  `V_z(x,y) = Ω J_z(r(x,y))`.
- There is one level-zero off-diagonal b-link `r(A_z,z) -> b`; additional
  diagonal entries carry computed payloads.
- A marked copy of `B` is intended to be inert while it is a literal field.
  This must be proved from the reduction position, not inferred from the
  equation `B =β Ω J_B(b)`.
- Parallel rounds may contract disjoint redexes and may enter abstractions.
  Arbitrary head reordering and duplication/erasure under binders are the
  first threats to the charge.

## First falsifier and tests

The first falsifier is a context that spends rounds on head/list work while a
marked `B` remains untouched, then exposes or duplicates that occurrence.  If
such a context is compatible with the proposed generator, “one exposure costs
one round” is false.  I will test, in order:

1. a residual/mark invariant for parallel substitution and the root step
   `B -> G(B)`;
2. head reordering before the marked field is exposed;
3. propagation below a binder, including duplication and erasure;
4. an exact one-step/open generator that avoids a normal compiler;
5. a hostile counterexample or a precise additional hypothesis (for example,
   an affine inert field) under which the charge is valid.

## Evidence and stop rule

Record exact source passages, failed variants, and any Lean stdin checks in
this directory only.  Stop with a verdict after a proof, a concrete
falsifier, or five variants blocked by the same missing invariant.  A
bounded/abstract check is evidence about the stated model only; it is not a
proof about arbitrary λβ reductions.

---

# Directed-charge review: five targeted probes

## Scope

The target is the narrowed first-step statement only.  The source is
`B = R R`, where `R` is normal, and the compared path is required to leave
the literal `B` source by its root generator step.  A separate spine that
spends rounds while an already-present `B` sits idle is explicitly outside
this target.  Idle rounds are therefore removable; the required residual
price is a path of at most `n-1` rounds after the first non-idle step.

## Probe 1 — forced first round

**Result: PASS under the stated scope.**  The private Lean theorem
`normalSelf_cases` proves that every parallel step from normal `R R` is
either the identity endpoint `R R`, or the unique root contraction.  Thus a
non-idle path from `B` has a first root step; if the full path has price `n`
and `n > 0`, the suffix has price at most `n-1` (idle prefixes/suffixes may
be deleted).  Evidence: `forced-root.lean`, `forced-root.log`.

## Probe 2 — independently colored residuals

**Result: PASS conditionally on inert-boundary hypotheses.**  Mark every
surviving `B` residual separately, project its interior to a fresh formal
name, and replay exterior rounds.  `notes/finite-sites.md` §3 gives exactly
the boundary invariant needed: exterior steps move, copy, or erase whole
closed-zero boundaries; interior work is omitted; the same step lifts under
binders.  `SlotEvaluation.Change.Edit.step/along` and
`DuplicationGroups.Copies.splitStep/follow` supply the corresponding formal
patterns.  The edit must be extended from the library's `loopZero` marker to
the actual generator `B -> G(B)`, with root contraction changing a marked B
to the open `G(f)` occurrence.  No affine-use assumption is valid: the
private control script proves one-round erasure and duplication, including
duplication under a binder (`round-counterexample.lean`).

## Probe 3 — inherited `f` at the C021 source

**Result: BLOCKED at a real missing lemma.**  Once the edit reaches an open
`G(f) ->* S(f_i)` and the precompiled `G(f) ->* Ω J_f(b)`, the next step
requires an ordered C021 certificate with `f` free and surviving in the
literal `r(A_f,f)` field.  The available `Links.extract` is only for
`Data`, `Closed`, and closed input terms.  It yields a chain after a closed
join, but does not state that the chain or its link proofs are uniform under
opening a payload.  Computed diagonal links are precisely where a proof may
inspect the closed spelling, so closed extraction cannot simply be
substituted with a variable.  A required missing statement is an
`OpenLinks.extract` (or a syntactic proof that the selected first color
change is the unconditional level-zero off-diagonal link) preserving the
formal `f` occurrence.

## Probe 4 — specialize and pigeonhole

**Result: FAIL.**  Specializing an open join at closed `B_i` gives a closed
C021 chain for each `i`, but the extracted chain may depend on `B_i`; its
computed payloads, common reducts, and proof schedule are all allowed to
vary.  There is no finite chain space or uniform node bound from which one
can recover a single chain with `f` free.  This is not repaired by choosing
two rigid zeros.  The needed conclusion is exactly the missing open
certificate from Probe 3.

## Probe 5 — replace precompilation by a one-step generator / normal prelude

**Result: FAIL to remove the same obstacle.**  A one-step generator makes
the `n-1` budget transparent (Probe 1), and an optional normal prelude can
delay the first root event by a chosen amount.  Neither changes the fact
that arbitrary head/list work in `G(f)` must be joined to the ordered C021
source while retaining `f`.  The open edit controls copies and binders, but
they do not turn closed computed-link proofs into open ones.  The same
`OpenLinks.extract` or unconditional-link lemma remains necessary.

## Verdict

The directed budget descent is sound through the forced first step and the
colored-edit stage, provided the actual generator proves the stated inert
boundary property.  The proposed implication is **not yet proved**: the
open inherited-occurrence/C021 certificate is a substantive gap, not a
compiler or idle-round issue.  No counterexample to the narrowed budget
claim was found; the old simultaneous-spine control is out of scope after
the first-step correction.

---

# Diagguard verdict

## Result

`normalSelf_cases` is formally verified in Lean 4.33.1 from `formal/`:

    LEAN_NUM_THREADS=1 lake env lean --stdin < forced-root.lean

The command exits 0 with no diagnostics.  It establishes the exact first
round fact for `B = R R`: normality of `R` leaves only identity parallel
steps or the root contraction.  Therefore every non-idle `n`-round source
path has a suffix of at most `n-1` rounds after the first root step.

The residual-boundary control also compiles:

    LEAN_NUM_THREADS=1 lake env lean --stdin < round-counterexample.lean

It exits 0 with four proposition-definition linter warnings only.  The
controls `eraseMark`, `duplicateMark`, and `duplicateUnderBinder` show why
the editing proof must color residuals independently; a marked B can be
erased or duplicated by an exterior redex, even beneath a binder.

## Implication

For a genuine generator with a boundary lemma mapping the forced root step
`B -> G(B)` to `f -> G(f)`, the open-edit part has a credible route.  The
existing finite-site argument proves the needed one-step facts for closed
zero boundaries and arbitrary substitutions.  The remaining implication
from an open join of `G(f)` to `Ω J_f(b)` and `S(f)` to an off-diagonal C021
witness is not established by the current library.

`Links.extract` is a closed theorem (`Data` and all payloads are `Closed`).
It gives no uniformity under replacing a closed payload by a free `f`.
Computed diagonal link proofs may inspect their closed payload, so
specializing the open join at different closed `B_i` does not recover one
finite chain with `f` retained.  The precise next lemma is either:

1. a generalized `OpenLinks.extract` for `Data` over `T α`, retaining the
   formal payload under binders; or
2. a direct ordered-certificate lemma proving that the first color change
   for `r(A_f,f)` is always the unconditional level-zero off-diagonal link,
   without using a computed diagonal proof.

Until one of these is proved, the directed charge is conditional rather
than a separation proof.

## Limits

The earlier context in which a separate spine spends all rounds while an
already-present B remains unchanged is not a falsifier for this narrowed
claim; the source is required to begin at `B=R R` and leave through its
forced root step.  No repository files, branches, GitHub issues, or public
records were changed.
