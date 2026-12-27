# Chain-referee report for the nine-event placement implication

H27-0624, base `2d6fe3160a8816a06a16f183d0a870122a509a89`. This is a private
review of the proposed strengthening of the H27-0524 shift. The fixed v2
minimum, visible switch, marked residual rectangles, and the restriction
`d < r` are treated as hypotheses. No claim is made here about existence of a
v2 minimum or about Q001.

## Verdict

There are two different statements here.

1. For **one selected, marked emission**, the shift can give a direct physical
   U host at the target. This is the `markedOrigin` conclusion in `shift.md`,
   and it is an existential statement for that mark.
2. The stronger claim that the last event in a nine-event block and the next
   canonical binder have one physical U source whose alpha history contains
   all nine actual call pairs under one closing substitution is **UNKNOWN and
   is not implied by the stated rectangle**. The implication is false if
   “same old line” means the same displayed old-child line rather than one
   explicitly tracked residual occurrence.

The missing premise is an occurrence-sensitive residual map that identifies a
single surviving slot through every one of the nine event transitions. The
current marked rectangles identify selected events and preserve their colors.
They do not identify the source slot of the next written selection with the
source slot of the preceding selection.

## What the shift actually supplies

For `d < r`, one can color the immediate operator lambda of a chosen A0
selection. Its color is emitted by that firing and, after the prescribed
projection, a marked R at the relevant field root. The direct-host argument
then supplies some physical U node for that particular marked R. Repeating
this argument for the nine events produces witnesses

```text
z_BB, z_BM, z_i, z_l, z_d, z_j, z_r, z_s, z_BB'
```

with no conclusion that these `z` values are equal, or even that the next
selected binder is a residual of the preceding selected binder. In particular,
the H27-0524 direct audit explicitly records that `j` is the sixth-round
written selection and **is not a residual of `d`**. A color from `d` may be
carried into the next field, but that does not make the actual `j` call pair a
payload of the same source occurrence.

The private Lean tile (`central/Tile.lean` and `central/Common.lean`) proves
the appropriate local result once an actual slot and a `Fit` ledger are given.
`RecordCall.coupled` yields one closing substitution for one selected slot and
its two complete inherited histories. It does not construct the slot
correspondence needed here and it does not identify two copied residuals.

## Decisive local copying counterexample

The independent control in `copied/copy_arguments.py` is a closed beta
counterexample to the required uniformity shortcut. Let

```text
I  = lambda a.a
K1 = lambda u. lambda w.u
K2 = lambda u. lambda w.w
C  = I
S  = lambda u. (lambda a.C) u
T  = (lambda x. (x I) (x K2)) S
```

Mark the one inner application `(lambda a.C) u` in `S`. The root call copies
that marked occurrence before either descendant is called:

```text
T -> (S I) (S K2)
  -> ((lambda a.C) I) ((lambda a.C) K2)
  -> C C.
```

Both endpoint roots retain the passive source mark and have the same R/A route
shape. The actual call payloads at the two marked descendants are nevertheless
`([S],[I])` and `([S],[K2])`. Since `I` and `K2` are distinct beta-normal forms,
no single closing substitution or common argument list realizes both calls at
the source cut. The reproducible output is in
`copied/copy_arguments.log`.

This is the same failure mode available in the v2 residual grid whenever a
nonlinear substitution copies a surviving source into two arguments and the
marked comparison chooses one descendant on the old line. Equal endpoint
syntax, equal bracket colors, or survival of the passive mark do not select a
common physical copy. The example is deliberately local and does not claim to
be a complete v2 installation counterexample. It does disprove the proposed
inference from the currently stated premises.

## Three targeted checks against repairs

### Same-round guards

The `r` round performs the root call and selected identity-guard work under its
operator in the same parallel round. The next canonical operator is the
post-round residual `E`, not a literal pre-round spelling. The payload tile
transports the pair through that internal work modulo open beta, which is the
right semantic statement. It does not preserve a unique physical host when an
enclosing residual can copy or erase the result. A proof that treats `E` as the
old operator, or treats a guard color as a new source event, overstates what
the tile establishes.

### Residual cancellation and newly exposed redexes

The inside-first diamond keeps only selected residuals. A selection present on
both arms cancels, an erased selection has no descendant, and a redex created
solely by an enclosing substitution has no source residual payload. Thus a
route color reaching a common endpoint cannot be used to infer that every
intervening canonical binder was the same selected residual. The endpoint
history records surviving brackets, not a bijection between all canonical
binders and all bracket tokens.

### The `d` R/A pair

At the `d` call `(lambda d.d) D`, the R record wraps the contractum while the A
record wraps the inserted occurrence of `D`. A source inside `D` can carry both
records on one lineage, but this requires an explicit occurrence witness for
that inserted copy. A source in the contractum context carries only R. Allowing
different `z` values for the two records at the final event does not establish
that the same `z` was used by the preceding and following canonical calls.

## Required repair

The nine-payload conclusion becomes a valid conditional lemma only after adding
all of the following.

* A single physical slot `z` is named at the A0 cut, with its complete source
  scope and initial term.
* Every canonical event in the nine-block is proved to be a surviving residual
  of the previous occurrence on that same slot. Copies must carry a branch
  identity, and erasure or cancellation must be ruled out on the chosen
  lineage.
* The alpha and beta histories at that slot satisfy one `Fit` ledger under the
  same transported context. Only then does `coupled` provide one closing
  substitution for both histories.
* For the `d` event, the proof names the inserted `D` occurrence and shows that
  both R and A are on that same selected copy before applying the nine-event
  induction.

Without these premises the correct status is **UNKNOWN**, not a nine-call
constraint. The direct-host statement can still be retained separately for
each marked event.

## Evidence and limits

`copy_arguments.py` was rerun with Python 3.12.5 and passed. The rich-payload
Lean tile was read from the private H27-0624 input and its recorded check
output. No repository files, branches, publication files, external systems, or
main-thread records were changed. This review releases the chainref scope at
2026-12-27 06:50 UTC.

## Reassessment after the proposed one-slot repair

The proposed repair removes the strongest objection in the first verdict if
the bracket is tracked as a **specific source bracket occurrence**. It does
not require `z_1 = z_2`, and it does not claim that the next written redex is a
residual of the preceding written redex.

I reran the finite nine-selection control with independent negative markers
on the eight earlier binders. It passed with

```text
Nine selections. Next binder emissions ['A', 'A', 'R', 'R', 'RA', 'R', 'R', 'A']
Later-round false inference rejected. Selected inner work accepted.
```

At the next binder after the ninth selection, one top-level A bracket has a
body containing all eight earlier markers in their nested R/A order. The
other A sibling contains only the last marker. This is the local computation
claimed in the repair. The `d` and `j` emissions are both represented by
identical sibling contents at the selected copy, while `j` remains its own
written selection. Thus the non-residual status of `j` does not itself break
the bracket induction.

Under the following explicit strengthened premise, the repaired inference is
sound as an ordinary conditional statement.

* Choose one surviving occurrence of the last event's R or A bracket, rather
  than all brackets containing its marker.
* The selected bracket's body is the complete previous binder word, and the
  induction has shown that this body contains all preceding canonical event
  records.
* The selected balanced bracket is transported through the marked residual
  rectangle without erasure or cancellation, and the target occurrence is in
  the old U region covered by the `d < r` restriction.

The bracket is then an indivisible token block. A copy can produce several
occurrences, but each chosen occurrence is wholly in one A0-cut slot. Applying
`RecordCall.coupled` to that one slot gives one closing substitution `rho` for
the complete alpha and beta histories. Since the earlier event records are
inside the selected bracket body, they are transported by that same `rho`.
This is the right use of the rich payload tile and avoids the invalid step of
identifying independently chosen source sites or copied descendants.

There is one wording issue that must be repaired in the formal proof. A fresh
integer marker by itself does not identify a bracket merely by saying “a
bracket containing the marker.” A later event can wrap a residual binder word
that already contains the marker, and a substitution can copy the marked
bracket. The proof must select the original balanced bracket occurrence by a
residual identity, or give the bracket constructor a unique event tag. The
finite control's top-level A/R occurrence is suitable, but syntactic marker
containment alone is insufficient.

Therefore my updated status is **conditional PASS for the repaired
one-slot lemma**, with the source-bracket identity and `Fit` instantiation as
the remaining formal obligations. The earlier closed-copy counterexample
still rules out the broader common-substitution claim when no single selected
bracket occurrence is fixed. This reassessment does not prove the full v2
installation or Q001.
