# Marker and ancestor review

[Final review](late.md) · [Current proof](../../notes/commands28/late.md)

Historical working notes. The local calculation and first open verdict precede the stage proof. For the direct checks use EtaCommon, AdminCommon, RawUniversal and PinnedIndices. See the ordinary coding construction in the final proof for the two assumptions isolated in the last report.

# Universal-redex audit

## Question

For a closed fixed spelling `y` of either actual C021 head `F = C` or coated
head `F = λx.Ω (C x)`, can one find a finite comparison
`y →* Z ←* F y` whose left path contains no redex universal for the protected
family `W(F,t)`?  A redex is universal when, for every closed `t`, one closing
substitution of its free names makes both children beta-equivalent to
`W(F,t)`; substitutions may depend on `t`.  A genuinely closed redex is
non-universal by definition.

## First target and assumptions

Inspect the permanent open binder in `C y`, whose stage syntax contains the
literal application `a M`.  The outer binder makes `a` a free name when the
redex is viewed locally, so it cannot be dismissed merely because the whole
term is closed.  The first possible counterexample is an administrative
redex under that binder, such as `(λv. f v) g`, where a common substitution can
make both children the protected half.  The first possible proof route is a
head-shape invariant: the inert `a M` position or the fixed normal fields of
the C021 stage cannot specialize to both children of `W(F,t)` for every `t`.

## Tests and stop rule

1. Check the actual permanent `(a M)` position under the binder, including
   substitutions for outer bound names.
2. Try an administrative expansion and a duplicated/erased version that
   preserves the fixed class.
3. Check whether a right-side reduct can force the left to use only universal
   redexes.
4. Test the coated `Ω` prefix separately; do not transfer the plain-head
   argument without checking the extra application.
5. Look for a closed/non-universal redex or a concrete universal-only finite
   comparison.  Stop at a proof, counterexample, or five failures at the same
   obstacle.

Keep all source, Lean stdin and logs private and portable.  No repository or
GitHub writes.

---

# First verdict: universal administrative redex and the concrete binder

## Result

The local claim that an open administrative redex is automatically
non-universal is false.  The redex

```
(λv. f v) g
```

is universal under the stated quantifiers when `f` and `g` are independent
free names: for each `t`, substitute both names by `W(F,t)`.  The two
children then become `λv.W(F,t) v` and `W(F,t)`, and the former beta-reduces to
the latter because `W(F,t)` is an abstraction.  This is checked in
`universal.src`; the actual family `W F t` is checked in `actualW.src` by
instantiating the abstraction body with `body F t`.  Both checks passed with
`LEAN_NUM_THREADS=1 lake env lean --stdin -DwarningAsError=true -j1`.

The actual permanent stage fragment is different: it contains a closed
operand `M` in `a M`.  A redex whose two children include that fixed closed
operand cannot be universal if the protected family has two inequivalent
members.  In particular, if a candidate redex has one child beta-equivalent
to a fixed closed `m`, universality would imply `m ≡β W(F,t)` for every `t`,
contradicting `Call.detects` plus two distinct tags.  Thus the inert `a M`
position itself does not provide a universal redex.  The canonical C021
spelling also has a closed root redex in the `F`/`fAt` component (the existing
`Stages.pathF` route), even when that component sits under the permanent
lambda; that gives a non-universal step on that canonical spelling.

## What remains open

This does not prove the arbitrary-spelling statement.  A beta-expansion may
put all currently available redexes under open names, and a comparison must
reach a common reduct with `F y`, not merely reach the canonical spelling.
The `J/J'` proposal is therefore not yet a counterexample or a proof: `J' =
λa b.(λv.a v)b` is beta-equivalent to `J = λa b.a b`, and the administrative
step is universal, but another closed redex elsewhere (or a right-side join)
could still witness a valid comparison.  The pending audit must establish
either an invariant forcing a closed redex in every representative, or a
genuine fixed spelling whose every finite left comparison is universal-only.

## Evidence and limits

Evidence: `universal.src`, `universal.log`, `actualW.src`, and
`actualW.log`; hashes were recorded in the working transcript.  The Lean
theorems use the repository's `Beta`, `Factor.openBinder`, and C021 `W`
definitions.  They establish the local universal example and the concrete
abstraction shape, not the global arbitrary-spelling theorem.  Status of the
global question: **UNKNOWN**.

---

# PinnedIndices audit

## Question

Does the `PinnedIndices` installation correctly extend the marker proof to a
raw endpoint that reduces to the painted spelling, and does it really give a
singleton operator with exactly a prescribed infinite computable set `A` of
hard positive rows?  The endpoint convention is the new one:

```
d = const pi
E = λu. u clean (box (job J))
S = forward
```

so level zero and every right/`twice` endpoint weak-head reduce to `clean`,
while positive left rows are supplied by the worker.

## Verdict

**PASS for the stated conditional installation; UNKNOWN for an end-to-end
closed-term construction until `Table` and `Worker` are supplied.**

`PinnedIndices.src` replays with one Lean thread and `-DwarningAsError=true`.
The final theorem is `FrontierResearch.Trap28.Call.Mark.prescribe`.  Its
conclusion is exactly:

* `Unique F` modulo beta;
* no service/hardness at level zero or on any right (`twice`) row;
* every positive left row `entry c (i+1)` is fixed;
* its service status and `AllTags` status are respectively `A i`.

The `Tape.clear` proof is the important boundary check.  It sends the level
zero and all right endpoints to `clean` by the explicit weak-head paths
`direct` and `side`; positive left endpoints are fixed using the worker's
certificate.  `real` then applies `noFree` to the actual forward reduction
from an emitted painted spelling.  Thus it does not confuse a beta-equivalent
spelling with a literal one.

The earlier raw-spelling audit also checks the missing generalization:
given a fixed raw `y` and `Red y (paint x)`, `rawFixedNonThin` proves
`Fixed F y ∧ ¬ Thin F y`, and `rawPaintedFixed` proves `Fixed F (paint x)`.
The same statements compile with `WeakHead.Path y (paint x)` by using
`Path.red`.  Therefore a raw endpoint which actually reduces to the painted
spelling is covered.  A bare symmetric `Beta y (paint x)` is a different
claim and is not silently treated as a forward reduction.

## Exact assumptions that remain

`prescribe` is conditional on two explicit structures:

1. `Table A select`: for every closed `F`, every selected row returns a fixed
   spelling, and every fixed spelling is hit at some selected row.
2. `Worker code r K A select`: the closed program `K` prints the required
   encoded row for every source spelling `x` and index `i`.

These are not proved by the Lean file.  They are ordinary computability
obligations, but they must be realized before claiming a concrete closed
operator.  A plausible construction is uniform: enumerate finite beta proofs
of `Fixed F y` on syntax codes, use a fixed-point spelling as a total default,
and assign the successive discovered spellings to the computable infinite set
`A`; a universal code interpreter can build the syntax
`F = operator r (data (x sc(code x)))` and run that search.  This argument
needs an actual coding/compiler and a self-reference readback, not merely the
existence of the two structures.

The table must enumerate **spellings**, not only beta classes: its `covers`
field requires exact syntactic equality `select F i = x`.  Enumerating one
representative per singleton class would not satisfy it.  Conversely, the
proof-enumeration construction has enough spellings because fixed terms have
arbitrarily many finite beta expansions.

## Evidence

Replay command:

```
LEAN_NUM_THREADS=1 lake env lean --stdin -DwarningAsError=true -j1 < lead/PinnedIndices.src
```

Replay completed without errors.  The source SHA-256 is
`50bf58cb00401b483b386ca520c86fb6e1ea59543e46ee266b50ed1c0f1dd2bc`.
The only reported dependencies for `prescribe` are the expected
`propext`, `Classical.choice`, and `Quot.sound`.

No repository, GitHub, publication, automation or shared-path changes were
made.  Global status: **conditional result verified; concrete Worker/Table
realization pending**.
