# The first split of a lost interval

22 December 2026. Issue #150, base 1190a18. The question left by
[late intervals](late-intervals.md) is whether one step that can remove
arbitrarily many groups can also remove one of arbitrarily high
branching degree. This matters because the proposed raw print can
specify its own degree, after reading the submitted proof.

Use the finite paths and matching endpoints of
[Gate intervals §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/gate-intervals.md#1-noncrossing-without-a-normal-form).
Test the bound first on a fixed endpoint. The intended argument uses
a canonical path that contains all the splits at once, followed by
an exchange with the single step. Check that internal work in a
copied residual cannot invalidate the bound. Then test iteration on
residuals, as needed for the comparison at a raw print. A proof only
for fresh, unprojected steps would not yet handle repeated approvals.

## All intervals on one finite path

Fix X, an additively labelled reduct Z, and one path in Z with
widths 0 and 1 ending at a chosen node. Let T(X,Z) be the union
of the positive intervals seen on backwards projections at **all**
intermediates of **all** paths to this specified labelled Z.
Use intervals with their positions, identifying repeats. By
noncrossing these form a forest ordered by inclusion. All leaves
are units. The children of a nonunit are its maximal proper
subintervals in the forest. Call their number its degree.

There is one path realizing the entire forest. In the current
subterm, if its root weight still has to increase, take the first
weak head step. Repeat until the target root weight is reached.
Then the root cannot contract again. Go to the child indicated by
the target path and do the same, finishing the off-path reductions
separately. Stop at the chosen node.

To verify this, use the induction on target size and spine increase
in the cited lemma. If the root will contract then the first weak
head step must occur. Pull it to the front by the exchanges in the
lemma. Each intermediate before its old position has a corresponding
intermediate with that step already taken. Any missing interval
was on the immediate operand edge of this weak head redex. It was
already present at the beginning, since the edge is intact up to
that step. The commuting projection gives the same path and widths
there. The induction therefore retains **all** intervals, and the
first step and the remaining task are determined by X and Z. If
the root will not contract, use the child induction, since work in
other children leaves the path unchanged. Thus the same canonical
path works for every competing path.

Along this path each nonunit I has a first proper split. The new
positive pieces are precisely its children. The firing redex
(λu.M) N splits the operand edge at a selected occurrence of u.
Consequently the degree is bounded by the number of right edges
on the path in M to that occurrence.

A useful syntactic detail is that every binder fired in this
canonical procedure is a copy of an original binder of X with
only substitutions of outside variables into its body. A weak
head step cannot work inside a binder that will fire later on
that spine. It can copy, move or instantiate it. After descending
through a frozen constructor that constructor never fires.
Inductively an untouched body can acquire arbitrary substitutions
from outside, including previously computed arguments, but this
does not change the path to any occurrence bound by the binder.
No substitution can insert a new such occurrence. Equivalently
mark all original binders, leaving the body-to-own-variable paths
marked. A head contraction splices into such a path only at an
outside variable, and such a variable is never a proper ancestor
of the selected occurrence. Thus all degrees are bounded by the
largest such path count in the finite source X.

## The local loss bound

Let e be one step X → Y, with operator λu.M, and fix any continuation
Y →* Z, including its induced labels. Then

    I in T(X,Z) but absent from T(Y,Z)
       implies degree in T(X,Z) ≤ max right depth of u in M.

Take the canonical path above. At its every prefix one may complete
the surviving copies of e first and still reach Z. Here is why the
**same** Z can be used. Start with e followed by the supplied path.
When a weak head step is prescribed, pull it to the front of the
remaining reduction. If already in the initial development of e,
that development now starts with it. Otherwise its residual is still
on the spine after the development and can first be moved to just
after the development, then to the front. Crossing a body step
retains that step, and crossing an operand step replays it in all
retained copies. Hence the remaining prefix is again a development
of the residuals of e, including the empty case. Frozen constructors
permit this argument separately in the selected child, with the
other children completed independently. This is just the elementary
strip argument with a distinguished initial step. By the exchange
squares the development at the current prefix ends at a reduct of
Y. All endpoint weights are preserved.

Take the prefix immediately before the canonical first proper split
of I. The development then must remove the interval on that very
operand edge, since otherwise I occurs on the path from Y. A step
other than contraction of this application retains the edge on the
projected path. In the backwards rule only the contracted redex's
operand edge can be lost going forwards. If an enclosing step copies
it, follow the selected copy. Only a residual of e can be contracted
by this development. Thus the application about to split I on the
canonical path is itself a residual of e. The untouched binder
argument above bounds this split by the original u-path in M.

In particular for a finite sequence of steps one may use the maximum
of their own bounds on the degree of any lost node in the original
forest. As long as that node survives, deleting other nodes can
only increase its degree. These statements compare finite matched
endpoints, with the initial labels for Y inherited from X. They do
not assume normalizability.

## Failure on the required residuals

The incoming comparisons at the prints use steps **projected over
other paths**. Even one and the same step can then remove a node of
arbitrarily high degree when viewed at the new start. In pure syntax
write

    g(v) = λa.a v
    D₀ = λt y.(λu.t t (g(u))) y
    W(x) = D₀ D₀ x
    e_m(x) = (λu.W(g^m(u))) x.

We have W(x) →² e₁(x) → W(g(x)). Under the operator binder of
the fixed e₁(x), repeat this computation n times. This gives
e_(n+1)(x) with its outer application and binder still intact.
Firing their redex is the residual of the single original step.
Take x = I and m = n+1 ≥ 2. Choose as labelled endpoint the immediate
result W(g^m(I)), and as path the descent into I with just the m
wrapper edges of g assigned one. At e_m(I) the canonical path fires
the outer redex immediately and stops with m separate units. There
is exactly one nonunit node, of degree m. At the endpoint itself
that node is absent. Thus this one residual can lose degree m for
every m, although the original binder's bound was two. In the
forest from the *original* source the high split is refined. There
is no conflict with the local bound.

The same issue affects a proposed trick of computing a flat guard
of arbitrarily high degree from a compact fixed generator. All
degrees at the generator are already bounded by its syntax. It is
precisely the reset after preparation that can expose a high degree.
This defeats the proposed use of a uniform bound per submitted step.
The example is about residuals in general. Whether special restrictions
on the repeated comparisons in the fixed point problem avoid such
preparations is separate.

## Evidence

Ordinary finite projection argument, conditional on the cited
labelled exchanges. Two scoped tests outside the repository passed
from formal/ with lake env lean --stdin, Lean 4.33.1.

- Widths.lean, SHA-256 b6b77a375dcbda7f77b8bf2724cd9e0979c455910e70b5e79e0a260a723618ce.
  Widths.boundPaths preserves the entire list of right depths of
  occurrences belonging to a binder under arbitrary substitution of
  outside variables, including under further binders.
- Arity.lean, SHA-256 4ce11ac03f5b3bc45f8a7c49d92f44337a6e5197f8f2d571e0351efbd601285b.
  Arity.grow and Arity.fire check the unbounded preparation and
  firing on the scoped terms.

Both displayed axiom checks use propext and Quot.sound. Neither test
includes the forest theorem. Freeze this route to separation. A new
argument would have to constrain **which** preparations can pay,
or avoid comparing costs on projected paths.
