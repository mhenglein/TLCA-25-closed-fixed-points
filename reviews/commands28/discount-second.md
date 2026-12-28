# Independent test of selection and the smallest price

[Current review](discount.md) · [Proof](../../notes/commands28/discount.md) · [Replay](../../notes/commands28/discount-replay.md)

The notes below retain the original independent question followed by the check on the strict source. The abbreviation W in the final argument now expands to Clock.drive with the selector, literal syntax code, handlers and last application exactly as checked. An earlier informal statement alone would have been insufficient. The first unused binder test was recovered as Beneath and its separate repair as Lifted. Paths to the inputs have been made relative to the replay. TRIALS denotes the external extraction directory.

## Working records

# Tagdecode audit

28 December 2026. Private scratch for issue #150, baseline `6a9f03a` / PR
#196. No repository or public changes.

## Question

Can the `taggedHeadCases` bridge for the actual C021/C025 classifier be made
literal by using an alternative closed classifier

```text
C' = lambda x. lambda a. J'(x,a)
```

whose parameter fields are normal syntax, while arbitrary input data are
decoded independently or placed only in the `Data` list? The test must not
silently replace `tr(encode C)` by the literal `C`, and it must not identify a
forced `h`-round delay with the minimum price of a beta class.

## First falsifier and route

1. Read the actual `Stages.body`, `Shorten.out`, and `Head.tagged` declarations.
   Write down the exact endpoint after each decoder/head prefix and check
   whether the final tag remains at a syntactically corresponding position.
2. Try a two-binder normal tag family with no proper closed redex-bearing
   subterm. Test the pending-tag, pending-decoder, and exposed-`Shorten.out`
   cases separately. A common reduct that erases or moves one tag before the
   classifier body is literal is a decisive falsifier.
3. Compare two possible repairs:
   - keep all arbitrary data as literal fields in a finite `Data` instance and
     put only normal templates in the classifier head;
   - use a separate decoder for each field, but prove an exact weak-head
     projection with pending fragments in the same position.
4. If the literal split reaches `Payload.shorten`, record precisely which
   hypotheses are needed (`X` fixed and off the list), and keep class-minimum
   claims separate from `Rounds` lower bounds.
5. Run one targeted Lean stdin check for the critical syntactic equality or
   counterexample. Stop on proof, falsifier, or five failed variants of the
   same pending-head obstruction.

## Success criterion

Either produce a direct ordinary proof that every common reduct of two tagged
witnesses is tag-preserving, a smaller recursive comparison, or a genuine
`Shorten.out` comparison; or give a concrete reduction showing that an
unevaluated decoder can erase/reorder the tag and therefore leaves
`taggedHeadCases` unavailable.

---

# Audit of the strict tagged-discount construction

28 December 2026. Private review only; no repository or public changes.

## Question

Does the current `Discount28` construction really support a separate free
operand for the selected index, and does it prove separation at the smallest
case `h = 2` (the parameter `a = 1`), rather than only for the earlier
two-binder gate?

## Result

No counterexample found. The strict source is materially different from the
informal `W_i/S/e_i/D` sketch and repairs the apparent selector issue:

* `Clock.drive` uses the delayed selector `sel k`, the normal tag `tag i`,
  and boxed fuel/handlers. `Clock.select` proves the literal path to
  `box (fuel F)`. The selector is therefore part of an ordinary operator
  conversion and is not silently treated as a literal `C`.
* `Discount28.Promo.Gate` is exactly
  `b = true ∨ n = pi ∨ n = box x ∨ n = ren Empty.elim e.pick`.
  Its `rename`, `subst`, and `keep` lemmas are present. The last branch is
  safe because `Promo.rigid` and `Factor.normalRigid` make the closed pick
  inert under `Par`.
* For `a = 1`, `layers 1 = 1`, `seedAt 1 i F = one (drive 1 i F)`, and
  `delayed 1 i F = chain 1 (seedAt 1 i F) · seedAt 1 i F`. `chargeI` forces
  the first identity supply to be paid. `chargeSeed` forces the last supply
  to be paid for `i ≠ j`; it is free only for the selected `j` because the
  special gate names the whole `seedAt 1 j F`.
* `Clock.charged` uses `Exact.reached` to show every target on the right of a
  classifier reduction is `Surface`, then `March.strip` and `Strict.charge`
  to obtain `b = r + (a+1)`. Thus it is an all-spellings lower bound, not a
  lower bound for only the displayed spelling.
* `Clock.chosen` supplies the selected `j` with one free last step and
  obtains a discounted receipt at `a`; `Scope.excludes` descends any alleged
  lower-cost spelling through `MeterProject.project`. `Scope.different`
  therefore proves `Beta (delayed a i C) (delayed a j C) -> i=j`.

## Strict check

Command run from the pinned formal tree (not `Bill1`):

```text
cd formal
lake env lean -DwarningAsError=true -j1 --stdin < "$TRIALS/Tiers.src"
```

The path used in the actual invocation was
`"$TRIALS/Tiers.src"`.
Exit code was 0. The output ends with the expected `#print axioms` lines for
`Discount28.Scope.floor`, `Scope.different`, `Scope.multitude`, and
`Stream.spectrum`; no `sorryAx` or warning appeared. The captured output is
`Tiers-current.log` beside this note.

Earlier `two_binder.lean`/`two_binder.log` was an independent scratch attempt
using `Stages`; it is not evidence for this result and did not use `Bill1`.
The generic shift identity there failed because `Option.map some` was the
wrong lift; it is deliberately not reused here.

## Remaining limitation

This verifies the strict Lean construction and the `a=1` boundary inside its
stated `Table`/`Program` assumptions. It is not by itself an end-to-end proof
of TLCA25 outside those assumptions, and the formal theorem remains a
conditional spectrum theorem. Keep the informal `W_i` claim separate from the
checked `Clock.drive`/`Scope` version.
