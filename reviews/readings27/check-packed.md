> The code outputs in the conclusion are L([A]) and L([B]). The shorter [A] and [B] denote the inner packs. Read [the derivation](../../notes/readings27/codes.md) for the exact implication. Occurrence on fixed states suffices. Occurrence on complete histories is a more general premise.

# Audit: the packed C021 default quotient

27 December 2026.  This checks the stronger set-quotient argument for the
coupling, using the literal one-binder C021 list and the guarded collision
rules.  It is not a publication claim.

## The proposed list

Let `D` be the default fixed-state fibre of `T`, and enumerate it as
`b_0,b_1,...`; write `B = b_0`.  Package the enumeration state as `t_n`,
with a closed successor `s` satisfying `s t_n =beta t_(n+1)`.  Use the C021
list with the ordinary application wrapper

    [U] = lambda h. h U,

and choose the print program so that

    E t_n       =beta [b_n],
    E (d t_n)   =beta [B].

The keyed implementation is the paired-spectrum one:

    E = Theta (lambda e r. [ (decoder (strip r)) F(e) ]).

The finite trial/decoder is only required to terminate on the selected
packages.  Index zero is the fallback, so every successful print in this
list is a default print.  The C021 classifier is the closed term

    C U =beta L([U]).

C021 exactness then gives `C b_n =beta C B`.  Since the only listed endpoints
are default endpoints, it also gives `C A !=beta C B` for the retained
endpoint `A`, assuming the paired-spectrum separation `A !=beta B`.

## Packed separation survives the allowed edits

Use the positive test at a fresh letter `f`:

    A (lambda x. f x) =beta D_0,

whereas the default reading is productive but nonpositive for `D_0`.
Guarded representations, §2, shows that this positivity/nonpositivity
property is invariant under every allowed collision edit

    N(s,t)  <-->  P(X)

with `X` on a complete history of the relevant closed operator.  The proof
allows independent edits, edits in labels, and edits under binders; it does
not require the edited decoder to reduce to the same spelling.  The only
requirements are the ones in that rule: the target is closed, the labels are
fresh in the displayed binders, and the edited sites are the guarded mixed
seeds.

Now compare any two extended histories of the literal C021 list ending at a
common raw reduct.  The old-wrapper position lemma from the stage/tail
argument (the same lemma used in paired-spectrum §2 and the older guarded-
observations argument) has two cases.

1. The old wrappers coincide.  Strip the common `lambda h. h` wrapper and
   the unchanged surrounding list syntax.  The endpoint would then be a
   common extended descendant of `[A]` and `[B]`.  The wrapper cannot be
   consumed by a guarded edit, so this gives a common descendant of the
   positive and default readings, contradicting the erasing-disagreements
   argument.
2. The old wrappers differ.  The wrapper carrying `[A]` meets a literal
   print from the other history.  Every such print is `[b_n]` or `[B]` and
   therefore has a productive nonpositive reading.  Guarded representations
   §3 preserves that reading after arbitrary mixed edits and preserves the
   old wrapper/print position alternatives.  Thus the common endpoint again
   contains a productive positive reading and a productive nonpositive
   reading, which paired-spectrum §3 rules out by strict subterm induction.

The same argument covers a print whose decoder has been edited internally:
at its initial exposure the content reads the selected default program, and
the §2 edit-invariance transports nonpositivity through later edits.  A
malformed or diverging decoder branch is not a literal successful print and
cannot serve as the print in case 2.  Hence

    L([A]) and L([B]) have no common extended descendant.

This is the key check missing from a bare appeal to C021's output kernel.

## Consequence for an actual operator

The guarded-representations injection argument does not need a decoder or a
section of `C`.  Let `K` be any closed operator with two fixed states whose
closed observation by `C` gives the two packed outputs above (equivalently,
the two values occur on complete backward `K`-histories).  If
`lambda t. U(t)` were not beta-injective, the collision construction would
produce a common extended descendant of `L([A])` and `L([B])`.  The packed
separation just proved forbids this.  Therefore the displayed term injects
all closed beta-classes into the fixed classes of `K`; `K` has infinitely
many fixed classes.

This is compatible with a set-theoretic quotient by the C021 kernel: the
quotient endomap induced by `T` only needs unary stability, and the default
fibre is pointwise fixed by `T`.  No representative decoder is needed for
that abstract quotient.  The obstruction is instead that an actual closed
operator retaining both packed code outputs is already forced to have
infinitely many beta-fixed classes.

## Assumptions and limits

* The enumeration of `D` is effective by dovetailing finite beta-conversion
  certificates.  If the intended default fibre were not c.e., this C021
  instantiation would not be available.
* Every print endpoint must remain in the default, productive nonpositive
  family.  Adding another retained positive print, or allowing an edit rule
  outside the guarded mixed-seed rules, invalidates the packed-separation
  step and needs a new audit.
* The wrapper-position claim is for the literal one-binder C021 list with
  the keyed two-unused-binder printer.  It is not automatic for an arbitrary
  classifier syntax.
* The argument is an ordinary proof relative to the cited guarded and
  paired-spectrum lemmas; no new Lean theorem was run.  It does not show that
  every arbitrary TLCA operator has two such observations, so the global
  TLCA25 count remains open.

## Verdict

C021 can collapse the default states extensionally, and the quotient does
not need a decoder as a set endomap.  That does not evade the protected-code
obstruction: the literal classifier's two actual code outputs `[A]` and
`[B]` have no common extended descendant, so any closed operator retaining
both at fixed states has infinitely many beta-fixed classes.
