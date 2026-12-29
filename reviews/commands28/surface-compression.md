# Challenge to finite compression

28 December 2026 · [Question](../../notes/commands28/surface-plan.md) · [SingleTable](../../results/commands28/surface/SingleTable.txt)

The one-slot obstruction tests the earlier coverage hypothesis. It gives no answer for a different list construction. The notes below are the independent checks in order. TraceTags and SingleTable can be extracted from the respective replay programs.

# Sparseattack plan

Question from #150 comment 8155682440: audit `lead/TraceTags.src` at head
6b26b131d9a5691b5e32f4a1de611b71e79f39bc.  The pilot claims that an exact
computable infinite set A of positive hard levels can be prescribed by
repainting every positively certified endpoint, while ordinary diagonals fill
the other rows.  Then test whether an infinite article list with uniformly
free deliveries can compress a finite case to one exceptional raw spelling.

Blind first test, before reading TraceTags:

1. Separate raw printed rows from all closed beta representatives and arbitrary
   fixed solutions.  Try to break exact singleton coverage through an unlisted
   representative, a right-reachable marker, or an ordinary diagonal whose
   delivery is not actually free at the protected pair.
2. Check quantifiers needed for “exactly A”: inclusion and exclusion at every
   tag, all certificates versus a selected certificate list, and whether A is
   genuinely infinite/computable rather than merely enumerable by the worker.
3. For the finite compression pilot, compare its assumptions to C025: a
   uniformly free article delivery must cover every fixed class with the same
   literal projection and cost, including the exceptional y and all own steps.
   Look for the first point where a marked receipt meets E or an uncontrolled
   self/application step enters the comparison.

Stop at a decisive counterexample, a proof of the stated pilot, or five
inconclusive probes at one obstruction.  Keep the blind model, source audit,
and speculative finite pilot separate.  All writes stay in this private
sibling; no repository, GitHub, agents, or automation.

---

# Blind review before TraceTags

## First attack on prescribed A

The proposed “exactly A” conclusion does not follow from a program that
repaints every positive *certified* endpoint unless the certification object
is complete for every closed fixed class and every spelling.  A finite or
partial Table can be vacuous: its rows may have no certified witnesses, while
the ordinary diagonal still creates untracked fixed points.  Even an infinite
computable A does not by itself provide a computable enumeration of all fixed
classes or a negative test for nonmembers.

Three independent failure modes need explicit controls:

* A marker printed on the right can be reached by an unrestricted right
  reduction, so “marked” is not automatically a hard left endpoint.
* The ordinary diagonal is not free just because it is the fallback row.  If
  one of its left redexes has children jointly instantiable to W(t), that
  delivery is charged at t.
* Controlling literal endpoints does not control every closed beta spelling or
  every unlisted fixed solution.  Singleton totality therefore needs a global
  Worker/Frame coverage theorem, not only a row-by-row table.

## Finite compression pilot

An infinite article list with uniformly free deliveries is insufficient unless
the list supplies a single bounded directed comparison for every fixed class,
and each article projects to a literal endpoint or another article under the
same cost.  C025's descent is sensitive to the side carrying the budget.  A
free delivery on the right does not pay for an uncontrolled own reduction on
the left, and an exceptional raw y can be reached only after an extra marked
receipt.  The first likely obstruction is therefore a loss of the literal
projection or a hidden change of side at the E boundary.

This is an abstract falsification only.  It is not yet a lambda-term
counterexample to TraceTags; the source may supply the missing coverage and
side controls.

---

# TraceTags source audit

## First verdict

`TraceTags.src` is a valid conditional realization theorem.  Assuming a
`Table` and a `Worker`, `Mark.prescribe` proves a genuinely singleton
operator and the exact hard-row predicate A.  I found no semantic flaw in the
marker, ordinary row, or `everySchedule` arguments.  It is not yet a complete
closed-term construction because the source does not construct inhabitants of
`Table` and `Worker` for a chosen computable A.

The strict source check passed:

```text
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true -j1 --stdin < TraceTags.src
LEAN_STATUS:0
```

Source SHA-256:
`7981a393ff0a1aed16eb8d9ddcacf8c88b19159e04e8a2a45c7de1e9a8f24971`.

## Exact theorem and assumptions

`Table A select` (source 3923--3925) requires:

```text
valid  : ∀ F i, A i → Fixed F (select F i)
covers : ∀ F x, Fixed F x → ∃ i, A i ∧ select F i = x
```

The equality in `covers` is literal equality, not beta equality.  `Worker`
(3932--3935) assumes one closed printer K/code that reduces every input row to
the corresponding `row`; it is not constructed in this source.  `row` shades
`select F i` on A rows and uses `point F` otherwise.

`prescribe` (3956--3967) then derives `Unique F`, no hard entry-0/twice rows,
and for every positive row `i+1`:

```text
Service(entry (i+1), t) ↔ A i
AllTags(entry (i+1)) ↔ A i
```

This really is “exactly A” at every protected tag, conditional on the two
ordinary computational assumptions.

## Marker and delivery checks

`Shape` has three relevant obligations (3636--3640): writing the marked
payload, projecting any zero comparison through a raw source, and stopping
before the clean marker `ink`.  Both actual heads pass `plainShape` and
`rigidShape`.

The marked path is safe: `noFree` (3681--3690) says that a zero/free delivery
from an endpoint to a painted fixed term would force the right side through a
raw source to `ink`, contradicting either fixedness or the clean-marker
barrier.  The marker being reachable on the unrestricted right is therefore
intentional and controlled, not an accidental hard-to-easy conversion.

The ordinary row is genuinely free: `plainEasy` (3816--3826) gives the zero
comparison for `point F`; `deliver` and `turns` preserve that zero delivery.
`real` (3869--3898) uses this to exclude unmarked rows and `noFree` to establish
the marked rows.

`collapse` uses `Tape.complete` to send every fixed closed term to
`F · clean`, yielding `Unique`.  This is full fixed-term coverage under the
literal equality supplied by `Table`, not merely coverage of a selected
family.

## Is a finite Table vacuous?

No.  It is inconsistent, not vacuous.  `Table` quantifies over every F and
every literal fixed term.  Even the one-index predicate `A i := i = 0` is
impossible: `ident` fixes `witness 0` and `witness 1`, while `covers` would
force both to equal `select ident 0`.  The private control
`table_control.lean` proves this and passes strict Lean.

More generally, any fixed term has infinitely many distinct beta-expanded
literal fixed representatives, so a finite set of literal selector values
cannot satisfy `covers`, even if the operator has only one beta class.  Thus
the infinite A hypothesis is doing real work: it provides infinitely many
literal certificate slots.  It does not by itself prove a computable Table or
Worker; those inhabitants still need a separate compiler/enumerator proof.

## Existing schedule proof

The late source also records every selected redex in an `Itinerary` and proves
`everySchedule` (3997--4063): under `¬ Thin`, any finite fixedness itinerary
contains a `Site` whose two children serve every tag.  `Trace.clean` handles
simultaneous child reductions recursively.  This independently confirms the
universal-step semantics used in the earlier late-family audit.

No repository, GitHub, automation, or public changes were made.

---

# Speculative finite-compression pilot

## Target

Try to replace infinitely many hard literal slots by one exceptional raw
spelling `y`, supplemented by an effective infinite article list covering all
fixed classes through uniformly free deliveries.

## First decisive obstruction

The `Mark.Table` interface cannot express this replacement.  With one hard
index, `Table.covers` still demands literal equality
`select F 0 = x` for every closed fixed spelling x.  A beta class has
infinitely many distinct fixed spellings, so even a singleton beta class is
not coverable by one selector value.  An article list that covers classes
rather than literal terms needs a different theorem interface; it cannot be
silently substituted into `prescribe`.

## C025 side/orientation check

The closest available escape is to keep the articles outside `Table` and use
the directed comparison theorem.  C025 requires a single bound b and, for
each fixed article/endpoint Z, a comparison of the form

```text
Compare b Z (Shorten.out (body c) U)
```

with a literal U in the covered set.  A Worker receipt
`Red (J · sc i) (encode article)` is a delivery from the printer, not this
left-starting comparison.  A “uniformly free” right receipt therefore does
not pay for or control the article’s own left reductions.  At the E/raw-input
boundary, the required C025 projection can be lost unless the same literal
endpoint-or-article alternative is proved after every own step.

There is a second literal loss at that boundary.  C025's projection returns
either the exact right term or an actual raw `End c` term.  An article that
only represents the same beta class is not a legal replacement for that raw
term.  Closing the article list under all such E-endpoints preserves the
projection but reintroduces infinitely many uncontrolled own comparisons; a
single exceptional y does not pay for those steps.

If the article list really supplies the C025 hypotheses, `Directed.Separate`
already gives infinitely many fixed classes outside it.  If it avoids that
conclusion, the first missing hypothesis is the literal directed comparison
or its uniform bound, not a harmless exceptional index.

## Exceptional y test

If an article has a zero/free left delivery to y (or y has one to an easy
article), `delivery` transfers `easy` and contradicts the intended hard
exception.  If the articles are only beta-equivalent to y with no directed
zero delivery, their class coverage does not supply the C025 comparison or
the `Thin` exclusion.  Thus the exceptional y cannot be both genuinely hard
and uniformly free-connected to the article list under the current semantics.

## Status

No genuine singleton counterexample to TLCA25 was constructed.  The source
pilot is sound conditionally; the finite compression proposal loses a literal
coverage hypothesis at `Table.covers`, and otherwise runs into the C025
left-side/uncontrolled-own-step obstruction.  This remains a speculative
review, separate from the source audit.
