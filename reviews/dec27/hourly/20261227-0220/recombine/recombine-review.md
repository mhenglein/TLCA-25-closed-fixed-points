# Recombination review (27 Dec 2026 02:20)

## Verdict

My first objection was too strong under the project’s residual-family
convention.  The example

    I = λu.u,  R = (λz.z) I,  X = (λx.x x) R

with

    X -> (λx.x x) I -> I I
    X -> R R -> I R -> I I

does not refute the intended empty-projection claim.  The one inner firing
on the first arm becomes two residual firings on the second arm, but the
whole residual-family exchange makes the arms mutually empty in the
project’s preorder.  `notes/resolution/universal-loops.md` §2 explicitly
proves this: square exchanges preserve labels and third residuals, cubes
compose the exchanges, and the context rule handles duplicated/erased holes
and several distinguished holes.  Thus I withdraw the earlier event-bijection
objection.  “Permutation-equivalent” must mean residual-equivalent/empty
projections, not a bijection of individual contractions.

## Assessment of the new induction

The proposed lex induction is sound in outline once that residual-family
exchange is made the primitive operation:

* If the current root is a designated hole, use its designated history; no
  backwards projection of the final hole or its ancestry is needed.
* If the common exterior root weight increased, the deterministic initial
  weak-head redex is unavoidable on every arm.  Exchange it to the front of
  each arm by the full residual family.  Each arm keeps its own endpoint
  filling, marks, and local weights.  The endpoint spine is unchanged while
  the initial spine sum increases, so the second lexicographic measure drops.
* If the root weight did not increase, no arm contracted that root.  The
  reductions split over the children; disjoint child histories can be
  recombined recursively, with exterior size decreasing.

This directly addresses the earlier concern about an outside substitution:
contracting the head first may copy or erase a selected source, but the
residual family records the surviving target copies and replays each arm’s
own later filling history.  No one-to-one event correspondence is required.

## Actual remaining obligation

State one explicit lemma before using the induction:

> For a finite family of paths from one weighted/scoped source to the same
> literal context with distinguished disjoint holes, and for the common
> deterministic head selection `h` outside those holes, each path `p_i` has
> a residual-family exchange `p_i ≃ h ; (p_i/h)` whose endpoint decoration is
> exactly its original hole fillings, marks, scopes, and weights.  The target
> hole lineages remain pairwise disjoint, including when `h` duplicates or
> erases other source material.

`universal-loops.md` §2 supplies the unweighted labelled version and says the
context rule extends to several holes.  The new argument should spell out the
two small extensions it needs: additive node weights commute with the same
exchange, and a filling open under binders is carried with a fixed local
scope/fresh alpha-renaming.  A “tag” must be a residual label descended from
the source, not an arbitrary path-specific identifier.  If those conventions
are already part of the task’s marking definition, this is a routine
instantiation, not a new obstruction.

Also state that “same context” is literal (up to the chosen alpha convention),
not merely beta-equivalent; otherwise the child split has no fixed hole
positions.  With that clarification and the finite-family exchange lemma,
the recombination claim is **PASS** and the empty-hole variant follows.
