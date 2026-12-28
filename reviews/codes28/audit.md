# Independent audit of E28

## Verdict

The Lean probe is sound under the hypotheses that it actually states. I found
no counterexample to `single`, `collapse`, `noRebuild`, `noPeriodic`,
`calibrated`, or `delayed`. The checked source is the code block in
`notes/codes28/probe.md`; `results/codes28/Probe.txt` reports no `sorryAx` for
these theorems (only `propext`, choice, and quotient soundness). The result is
conditional on `Thin C`, `Law H C`, and two inequivalent `Tstep`-fixed inputs
with the same C-code. It does not prove that every fixed point of H is a code,
or that a code-recovery program exists.

The waiting extension in `escape.md` is a useful diagonal outline, but is not a
verified theorem yet. I found no semantic counterexample once its intended
construction and quantifiers are supplied; the objections below are genuine
gaps in the written argument.

## Probe review

`single` is an unconditional syntax lemma: a reduction of the rigid displayed
term can be pulled through the reader and `scan` gives exactly the two stated
substitution cases. `collapse` correctly rules out the input-dependent case
using the two fixed inputs. `noRebuild` then uses `Live R C` only to contradict
the resulting constancy. `calibrated` and `delayed` correctly use periodicity
to exclude the remaining constant case. `Periodic` is positive-period
periodicity, and `ray` rules out a return on the rigid T-orbit; there is no
hidden eta or extensionality assumption in these statements.

The two diagnostics in `Field.txt` and `Size.txt` are expected replay variants,
not failures of the checked probe.

## Objections to the waiting extension

1. The outside construction never defines the uniform self-referential compiler
   whose outputs are the `z_i`, nor its normal/event branches. “Use the syntax
   totalizer …; unspecified columns may return Ω” is not enough to establish
   that the terms are closed, that every selected event changes precisely the
   indicated columns, or that the common event search is synchronized. The
   first-event contradiction from A019 can repair this, but the compiler and a
   first-event lemma must be written down.

2. The calibration quantifier is ambiguous and, read literally, does not match
   the Lean theorem. `calibrated` needs
   `∃ q, Periodic H (C (R (C q)))`; `escape.md` says
   “`C(R w … w)` is periodic for some one code `w`.” If `w` means an arbitrary
   closed term, or means the code value rather than its preimage, replacing all
   tuple entries by `C Z` does not preserve the calibration. The statement must
   explicitly quantify a code as `w =β C q` (and do the same after inserting
   independent H observations).

3. For a tuple reader, “abstract a single variable replacing all tuple entries”
   is valid only after defining the transformed unary reader, including every
   internal H observation and each independent iterate. The outside argument
   does not state this construction. In the inside-image argument, the claim
   that calibration at `C U` is “unchanged” needs the corresponding lemma using
   `H(C U) =β C U`; it is not immediate merely from the original calibration.
   Hidden constants or a reader not genuinely parameterized by every listed
   input would also defeat the abstraction step unless excluded.

4. The inside-history proof conflates an event being true with its being found
   within the depth-m bounded search. To take a least triggering depth, define
   the event set and depth-bounded search precisely, prove that all referenced
   times are `≥ -m`, and prove that any c.e. event is eventually eligible. Only
   then do earlier no-event depths yield
   `p_(i,t) =β T^(m+t) p_(i,-m)` and justify the collision/recovery
   contradiction.

5. “Two distinct pairs of indices and times” must quantify all
   `i,j,n,m ∈ Nat`, including same-column collisions at different times and
   `n=m=0`. The collision contradiction uses `ray` and `Thin C`; without this
   full enumeration it proves only a restricted nonrepetition claim.

The stated limits are important: the outside result certifies only that `z_i`
is outside the image at time zero. It does not show that an H-orbit stays
outside the image, has a complete past, or contains a fixed point. Thus even a
completed waiting proof would obstruct the tested recovery form, not settle
Q001 or establish a third fixed class.
