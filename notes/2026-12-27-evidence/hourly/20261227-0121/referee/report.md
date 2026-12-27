# Referee report: H27-0121 claim 8108590050

## Verdict

The implication `t_j >= j+1` is **not rigorous under the stated premises**.
At most, conditional on an intrinsic restriction/completion lemma, the
argument gives `t_j >= j`: if `t_j < j`, the proposed restriction and prepend
would be a reading of `x` of depth `h+t_j-j < h`, contradicting `h=a(x)`.
When `t_j=j`, the constructed reading has depth `h`, but there is no
contradiction without proving that the first mismatch is reflected after the
prefix cancellation.

## Missing obligations

1. The restricted reading of `u_j` must have a literal `P` bottom and a
   canonical marked history. Prepending the `j` right restrictions must produce
   a valid *marked shortest* `x` reading, not just an unlabelled reduction of
   the right depth. If a P extension is chosen, its choice must be determined
   by the selected residual history, not by an unrelated common reduct.
2. One needs a residual/marking lemma identifying the comparison after
   cancellation:

      firstMismatch(D_r,S) = r
      ==> firstMismatch(D_{r-j},S') = r-j.

   This requires both preservation and reflection of the marked mismatch and
   preservation of every earlier matched slot. The cube in
   `universal-loops.md` gives commuting residual maps for fixed paths, but does
   not give unique ancestry for a visible application or injectivity of a
   marked-context map. The note explicitly allows such context maps to have a
   kernel. “Persistence” of one selected old occurrence is weaker than this
   reflection statement.
3. The notation must say whether `D_{r-j}` starts at `x` or at `u_j`; the
   claimed reindexing is not well-typed until the shifted prescribed history
   and its labels are specified.

## Concrete manual falsifier for the missing step

The existing pure-beta control from `padded-minimum.md` is enough to refute
the generic ancestry inference needed here:

    (lambda v. F_K^d (B v)) B  ->  F_K^d (B B).

The visible `B B` after substitution has a right `B` supplied from outside;
that edge is not a residual of the old right edge. The residual square still
commutes, and the displayed application persists, but deleting/reindexing a
common block does not identify which marked edge carries the next mismatch.
The short interval can contain the translated long interval, so noncrossing
and cube commutation do not imply mismatch reflection. The same issue is
recorded in `reviews/padded-minimum.md` and in the sibling budget report.

Thus a first mismatch at `r` need not become a first mismatch at `r-j` on the
prepended reading. A v2-specific clean-edge/unique-residual theorem could
repair the argument, but it is not among the current hypotheses.

## Handoff status

Read-only review. Repository remained untouched at `main`
`2d6fe3160a8816a06a16f183d0a870122a509a89`; no build or external action.

## Addendum after `anchor/prefix.md`

The new prefix argument supplies the previously missing *scoped* shift
lemma, provided its marked-chain premises are accepted. Completing at the
original S corner before restriction gives `V_j` a literal bottom; the marked
wrapper convention and forward residual persistence then preserve the first
`r` designated sites. The grid identity
`D_(r-j)/Y_j = A_j ... A_(r-1)` is a forward projection, so no inverse
reflection of arbitrary addresses is needed. Under these premises the
strict conclusion `t_j >= j+1` is conditionally sound: equality would produce
the shortest `S'` with first mismatch `r-j`.

The `(lambda v. F_K^d (B v)) B` control does **not** falsify this narrowed
claim. It only shows that an unmarked visible right `B` need not be the
residual of the old right edge. The prefix proof tracks the two designated
wrapper sites from one marked display and never identifies that right edge by
reverse ancestry. Thus the control remains a falsifier for the earlier
unmarked/noncrossing shortcut, not for the marked suffix shift.

`Prefix.lean` formalizes only the arithmetic consequence of the abstract
`Shift` premise; it does not prove the lambda-calculus marked-chain lemma.
The result should therefore be recorded as **conditional on the explicit
mark convention, unique-supply persistence, and forward grid projection**,
not as a consequence of cube commutation alone.
