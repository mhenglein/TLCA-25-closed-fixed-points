# Packing bound for right edges under one beta step

H27-0728 private review of the proposed frame-packing lemma.  I interpret
`w(T)` as follows.  A path is a root-to-node path in the syntax tree.  Its
selected right edges form a packing when no single **occurrence** of a frame
contains two selected edges in its open skeleton.  Occurrences of equal frame
skeletons in two copied branches count as two frames.  Frames are transported
by residual occurrence through a beta step, using the open skeleton projection
(`Mesh.barrier` in `central/Slots.lean`).

## Verdict

Under that occurrence-based interpretation, the lemma is correct.

For a step `(λx.M) N`, let `e` be the largest number of right edges on a
path in `M` from the lambda body to a bound occurrence of `x`.  A packed path
in the contractum either has a source path with the same selected edges, or it
enters one substituted copy of `N` at an occurrence of `x`.  In the latter
case, let `b` be the number of selected right edges on the path from the body
root to that occurrence.  Pulling the path back replaces those `b` edges by
the single old operand edge of the redex.  After deleting at most `b−1`
selected edges to repair any frame collision, the pullback is a source
packing.  Hence

```text
w(contractum) ≤ w(source) + (b−1)_+ ≤ w(source) + (e−1)_+.
```

The deletion is needed because several selected edges in the body collapse to
one source operand edge.  It is the only loss.  Every frame not spanning the
redex has a residual covering the corresponding old and new skeleton edges.
A frame that spans the redex contains the lambda, the application and the
chosen bound-use path.  Its residual therefore covers the old operand edge,
the replacement edge into `N`, and all corresponding edges in a surviving
copy.  Overlapping frames do not require a laminar decomposition.  Pull each
frame occurrence independently and check the same packing inequalities.

## Frame-covered redex

Suppose the redex application itself lies on a frame skeleton.  A path entering
`N` has its bound-use path inside that same frame.  Since a packing cannot use
two right edges covered by that frame, `b ≤ 1`.  The frame covers the source
operand edge and the replacement edge into `N`, so the replacement preserves
the packing count.  If `b=0`, the replacement edge is a left edge and the old
operand edge is simply removed.  Therefore

```text
w(contractum) ≤ w(source)
```

even when the syntactic right depth of `M` to `x` is large.

The “holes cannot capture `x`” condition is essential here.  It ensures that a
bound occurrence of `x` in the path is an actual skeleton position of the
spanning frame, rather than a variable hidden inside an independently filled
hole.  The open residual projection also has to be occurrence-sensitive.  A
source frame copied into two branches gives two residual frame occurrences,
each covering its own branch.

## Limits and failure mode

If `w` identifies equal frame **skeletons** across different copied
occurrences, or if frames are allowed to be selected afresh in the contractum
without a source residual, the statement is not justified.  The packing
argument relies on residual occurrence identity and on the no-free-variable-
operator condition to transport each frame through substitution, copying and
erasure.  Those hypotheses are exactly what `Mesh.barrier` supplies.  No
counterexample was found under the occurrence-based definition.

Status: **conditional PASS**.  The numerical bound is an ordinary proof once
the residual-frame transport and occurrence convention are made explicit.  It
is not currently a standalone Lean theorem, and it does not by itself prove
the global TLCA claim.

Private scope released 2026-12-27 08:xx London.  No repository files,
branches, builds, issues, or external records were changed.
