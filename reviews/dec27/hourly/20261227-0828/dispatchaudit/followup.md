# Dispatch audit follow-up

Date: 27 December 2026 (08:xx GMT)
Base: `2d6fe3160a8816a06a16f183d0a870122a509a89`
Scope: reassessment of `central/induction.md`; no builds, copies, repository
or external writes.

## Correction to the first report

The first report incorrectly described `central/check.py` as testing only a
root mark. `Closure.wh` passes the inherited `b` flag to both child closures
and to the captured lambda body (`bc`); `normal` then descends under that body
with the flag. The existing output

```text
loop 0 tree flags 1 after fold 0
loop 1 tree flags 2 after fold 0
loop 2 tree flags 3 after fold 0
loop 4 tree flags 5 after fold 0
loop 8 tree flags 9 after fold 0
loop 16 tree flags 17 after fold 0
```

is therefore evidence of internal pre-fold flags, not merely a root flag. The
bullet in `report.md` saying otherwise is withdrawn.

## Reassessment of the new induction

`central/induction.md` addresses the substantive body-mark objection. Its
inductive data class `D` permits a paint at the whole root and recursively
inside every child. The successor step does not assume a clean case body:
`succCell` carries the case flag to the whole `f c` result, while the
predecessor remains arbitrary and is handled by the induction hypothesis.
`fill`/`lift` preserve `D`, and the final `fold` reads every `V`, `L`, and `A`
node as an operator (including the numerical index at `V`). Thus the live
vertical Scott tower found by `foldtrace` can exist before `out`, but it is
cleaned by a complete fold. This is exactly what the old report had treated as
an unproved origin restriction.

Under the stated assumptions — the normalized input is
`λd.d E N_j`, tested marks are confined to `N_j`, the unmarked `front`/`back`,
`frame`, `fill`, and data operations have their specified behavior, and the
chosen path reaches the complete `out` fold — I found no actual runtime-index
step that sends a live flag into the body of a variable or syntax constructor.
The expanded ordinary induction is a valid route for the central dispatch
claim. The generic body-mark example is no longer a counterexample to that
claim; it is a pre-fold stress test that rule 4 consumes.

## Remaining inference to make explicit

One boundary is still compressed rather than fully discharged in the text:

* The `D` induction assumes `d,u,w,c` and the initial parsed `x` supplied to
  `fill` are clean data of the required shapes. The phrase “the base `x`
  parsed above is clean” relies on the unmarked `plain`/closedness correctness
  of the v2 parser and on the corresponding clean-data lemmas for `front`,
  `back`, `default`, and the `field` constants. If “correct unmarked behavior”
  includes those lemmas, this is satisfied; otherwise it is an assumption,
  not a consequence of the metadata induction alone.
* The earlier `dispatch.md` paragraph on `seek`/`meet` still gives only a
  prose finite-fuel induction. It needs to state that an arbitrary decoration
  on the fuel/threshold numeral is consumed by the same zero/successor rule
  and can leave only a paint around the selected whole packet or `id`, never a
  mark in `w`, `lo`, a parsed word, or a `field` child. `selector` plus a
  finite induction appears sufficient, and I found no counterexample, but the
  sentence should be connected explicitly to `D` before calling the full Raw
  route closed.

These are scope/bridge obligations, not the earlier claimed failure of the
Scott fold. If the clean unmarked-data and complete-fold assumptions are
accepted as part of the claim, the central objection is resolved. The result
remains conditional and is not by itself a verified solution of Q001.

Investigation released at 08:xx GMT, 27 December 2026.
