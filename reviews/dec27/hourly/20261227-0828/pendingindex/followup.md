# H27-0828 pending-index follow-up

Date: 2026-12-27 08:43 GMT
Base: `2d6fe3160a8816a06a16f183d0a870122a509a89`
Scope: reassessment of the new Wild/Safe hypotheses; no builds, repository
changes, or external writes.

## Short answer

Under the hypotheses as intended, an index cannot reach a **protected paid
field** on the permanent S-side display. The proof is a valid colored-grid
contradiction. It does not, by itself, exclude an arbitrary live box in an
active payload that is later crossed or erased. To claim exclusion of every
“paid host”, the word *paid* must therefore mean the named live residual whose
field is already covered by the permanent-S invariant, and the clean path must
start at the exact same decorated cut as the paid path.

## The one-color grid lemma

Fix a cut and a color predicate `h` selecting only the proposed paid birth.
Let `No_h(R)` mean that the relevant payload/region of decorated term `R` has
no live box of color `h`. Let `Permanent_h(Q)` mean that every `Path` reduct of
`Q` still has the selected live box on the protected S field.

If the same exact decorated cut `X` has

```
p : Path X P       with No_h(P)
q : Path X Q       with Permanent_h(Q),
```

then there is no such pair of paths. `Path.grid` in
`20261227-0728/central/Grid.lean` gives a common endpoint `R` with paths from
both `P` and `Q`. `Step` has no constructor that creates a new live box; root
substitution can only copy a box already present in the source/argument. Thus
`No_h` remains true along the continuation from `P`, while permanence gives an
`h`-live box along the continuation from `Q`, contradicting the common `R`.

The predicate must be region-local and closed under the exterior context. A
global “the payload endpoint is clean” statement is not enough if a later
substitution can insert a colored argument from outside that region. Closed
payloads, or the `Step.supplied`/`Path.supplied` transport below, supply this
closure.

## Wild/Safe induction

The proposed invariant can be maintained as follows.

1. **Dormant payload.** A dormant atom is literal `Raw(C,t)` with bare normal
   `t`. There is no selected redex inside `t` at which a paid box can be
   introduced. `rn` and `ps` transport a whole index component and do not move
   an exterior box into its interior. A box already outside the component is
   not an index host.

2. **Variable `N`.** A variable has no internal application/lambda selection.
   It can be copied or discarded as a whole, but cannot create a paid box at an
   interior position.

3. **Non-variable `N`.** At an exterior cut the assumed form is
   `λd.d E m`. Coloring a position inside the supplied index `m` leaves the
   term in the Safe grammar: the only allowed arbitrary color is in the
   `tr(i)`-operand position. The required path is the assumed
   `S(Wild) →* Safe` normalization followed by the assumed decorated path of
   `Raw(C,Safe)` to a zero-live-box term. This is a path from the same colored
   source, not merely equality after erasure.

4. **Already-active payload.** If the payload has already been activated, the
   Safe syntactic shape is no longer needed. The stated universal property
   “activated payload has a no-live-box path under *every* Wild filling” is
   exactly what is needed: instantiate it with the current colored index,
   including a color at any position of a newly supplied index. If a proposed
   paid field is protected on S, apply the one-color grid lemma to this path.

5. **Early reductions and supplies.** A marked reduction made before
   activation is a `Path` prefix. Compose it with the Wild/Safe suffix. For a
   substitution, use `Step.supplied` and `Path.supplied` (the latter is in
   `20261227-0828/central/Go.lean`) to lift the chosen suffix through every
   copy, with the mark scope lifted by `ps`. The universal Wild quantifier is
   needed because distinct copies may subsequently reduce independently. The
   `seePs`, `seeHit`, and selector lemmas in `Q.lean`/`Go.lean` support this
   exact transport; `Case.zeroCell` and `Case.succCell` show the two dummy
   projections preserve arbitrary labels in the local fully-applied fold.

6. **Closed pair before final substitution.** Do not compare a path before
   substitution with a path after substitution as if they had the same source.
   First lift *both* paths through the same decorated `ps` substitution. The
   `ps_ps`, `Hit.subst`, and `Path.supplied` laws preserve the closed pair and
   its lexical boxes. If the pair is duplicated, apply the clean suffix to each
   copy; if it is erased, that copy cannot be the final paid field. Closedness
   prevents an exterior free name from entering the pair between the two
   paths. The old linear-wrapper invariant is still needed to say that the
   observed S pair is the same physical occurrence rather than an unrelated
   copy.

This gives an ordinary induction for every path/cut once the exact decorated
source is fixed. It also explains why “use the original index first and reduce
its copies” remains the right order: the original Wild filling is chosen first,
then `Path.supplied` transports its reductions to all copies.

## Remaining logical gap

There are three ways the proposed conclusion can still overreach.

* `S(Wild) normalizes to Safe` is not enough if “Safe has a clean path” means
  only one erased spelling or one annotation. The clean-path hypothesis must
  quantify over every allowed colored `tr(i)` operand, or the active-payload
  universal Wild property must cover that case. `Path.grid` cannot compare
  paths whose decorated sources differ.
* A box inserted at a later marking cut is not on the earlier unmarked source.
  Project the color and insert the marker before both paths at that cut; do not
  invoke `Path.grid` across a change of decoration.
* A live box in an active payload that is not shown to lie on the permanent
  S-side field may be crossed or erased on the clean path. Grid confluence
  alone does not contradict that. The bridge from “actual paid host in a
  maximal index” to “h-live box on the protected S field” must be stated and
  proved separately.

Consequently the sharpened result is: **no protected paid field can be reached
under the exact universal Wild/Safe and same-source hypotheses; arbitrary
unprotected active boxes remain outside this argument.** This is a conditional
obstruction, not a complete solution of Q001/#150.

## Evidence and release

Read-only evidence: `Grid.lean`, `Q.lean`, `Go.lean`, `Case.lean`, the prior
`central/binding.md`/`component.md`, and the v2 `candidate-v2.md`. No Lean or
full installation was run, per scope. The earlier bounded counterexample in
`decorated_pending_index.py` remains relevant only to the unrestricted
arbitrary-decoration claim; it does not refute this stronger protected-field
lemma. Investigation released after recording this follow-up.
