# H27-0524 shifted-event review

## Verdict

The direct-event transfer is **PENDING**, with two independent gaps. The
ordered-history marking idea is locally plausible once a particular residual
event is known, but the current note does not establish the residual event
identity after the shift. Its final pigeonhole step also uses an unsupported
bound on the number of physical nodes in `U`.

## 1. The source-event shift is not a consequence of the stated square

The starts counted by `t_d-t_(d-1)` are events in the selected residual path
of `D_d/S`. The note then says that, after restricting to `u_(d-1)`, these are
selected residuals of `A_(d-1)` and hence of the original `A_0` path after
projection over `Y_(d-1)`. A path-level equality of the projected scripts does
not by itself give this event-level statement. The proof needs a tagged
residual lemma with the following data.

* Tag each of the two source redexes immediately before its round in the
  `D_d/S` rectangle.
* Show that the tag survives the restriction to `u_(d-1)` and is a residual
  of a selected source redex of `A_(d-1)`, rather than a redex newly exposed by
  the other side of a substitution.
* Transport that tagged source through the `Y_(d-1)` square to a selected
  source occurrence of `A_0`, preserving its round and its application-to-
  binder edge.

The existing stationary result tags starts as residuals of a fixed `D_j`
selection, but it does not state this additional transfer through a different
`B` prefix and the continuation `J`. The diagonal note itself lists this as a
remaining obligation. It is therefore not yet enough to conclude that the
two events are the first and ninth selected rounds of `A_0`.

The nonfree contrapositive is repairable after that lemma. If a surviving
source redex has `I` as an operator/operand or at least two leading lambdas,
that shape persists under internal reduction, lifting and substitution, so a
surviving copy that is literal `B B` is indeed nonfree. The marker must be
specified precisely, however. A marker on the operator's **binder word** is
copied into the emitted `R[b]`. A marker on the application word is instead a
prefix outside that `R`, and the current phrase “top-level letter on the
selected operator” does not choose between these cases.

## 2. The `n^4` pigeonhole has no established finite universe

The note says that the pair of physical `U` nodes has at most `n^2`
possibilities. This is not available from the v2 record-length bound. `U` is
the result of the right `B_0` path, and beta substitution can duplicate an
old input. The prior stationary record explicitly leaves `|u_j|` unbounded for
general `q`; `q <= n` bounds the number of rounds, not the size of the
resulting syntax tree. A term with a duplicating body already grows
exponentially in the number of rounds.

This matters because the note deliberately uses fresh physical `U` integers
and says that the pair is a pair of “written U nodes.” It cannot silently
quotient those nodes by their original `x` labels. Distinct physical copies
can have the same original label while contributing to different marked roots,
and the argument is explicitly occurrence-sensitive. Without a proved source
image bound, the `b/(p n^4)` recurrence and the subsequent repeated-pair
conclusion do not follow. A repair would either prove a bound on the number of
relevant physical hosts after the `B_0` path, or redo the counting over a
bounded source label/event type and prove that quotienting preserves the
marked root occurrences.

## 3. Simultaneous common `N` is still conditional

The common-print square fixes one `j` and builds one extension over its
`k`-layers. The diagonal needs, for many different `d`, one extension that
retains two roots at each pair of depths and carries all source tags to the
same switched wrapper. Confluence gives a common reduct of the finite paths,
but it does not by itself preserve every marked occurrence. The proposed
“residual union” must prove that the two roots for every `d` are protected
lineages in one common continuation and that no completion for one `d` erases
or duplicates the marked lineage for another `d`. The existing square text
does not state this multi-`d` occurrence-preservation lemma.

The relative-depth arithmetic is sound conditional on that lemma. For a fixed
`d`, the two depths are `l-r+t_d-1` and `l-r+t_d`, and the first/last-start
count at `p=9` can supply at least `b` qualifying blocks. These local facts do
not solve the physical common-extension and source-image gaps above.

## Disposition

No counterexample to the local ordered-word calculation was found. The
smallest exposed-branch control remains non-minimizing, and the earlier
preloaded-print switch still defeats an exact first-print provenance claim.
This shifted-event argument should remain a conditional scratch result. Its
first decisive repair test is a tagged residual replay through `Y_(d-1);J`
for one qualifying `d`, followed by an explicit bound or source-quotient
lemma for the physical `U` hosts. No Lean or repository checks were run.

## Final repair check

The new files address the two objections under the strengthened hypotheses.

* `shift.md` now gives an explicit selected-residual map from the `D_d/S`
  event through `J`, back through the `B` columns, and to an `A_0` source
  address. It also marks the immediate operator lambda, which is the word
  copied into the emitted `R`. This closes the event-origin objection at the
  level of the stated marked-grid premise. `Origin.nonfree` and
  `Origin.markedOrigin` compile in the concatenated Lean input, with only
  standard axioms reported.
* The physical-node counting objection is discharged for the stated v2
  record. `U=u_1` is a literal subterm of the submitted endpoint `T`, and the
  literal syntax encoding gives `|U|≤|T|≤n`. No bound on later `u_d` is being
  used. The finite tagged replay also distinguishes the old-U roots from a
  duplicated guest sibling, and rejects the sibling under the direct-origin
  test.
* `tail.md` specifies one full `D_r/S` corner and one fixed continuation,
  rather than joining independently completed cuts. Its deepest-first masking
  construction is the right way to make the multi-`d` roots coexist in one
  extension, assuming the prior protected-wrapper and residual-mask lemmas.

This is therefore a **PASS for the two specific objections under the new
explicit grid, support, and persistence premises**, with the broader result
still conditional. `Origin.lean` proves the abstract origin lemma, and
`tagged.py` tests a finite adversarial duplicate, but neither establishes the
full v2 grid or the `dom`/`spent` instantiation for every minimum. The direct
event theorem must retain those premises explicitly. It remains no proof of
Q001, separation, or the total fixed-point spectrum.
