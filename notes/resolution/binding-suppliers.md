# Which bindings can supply long runs?

24 December 2026. Main 46bd8f3. [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8042447828)
and [external test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8042753390).
Reviewed ordinary argument.

## Question and route

Suppose H(t) has no root-active covering but H(Ω K₀) =β H(Ω K₁).
The [walk from this equality](binding-order.md#2-one-walk-with-no-fixed-bundles)
gives infinitely many bindings B which carry the same later
occurrences. Can temporary calls, however numerous, supply the
next bindings without long chains of dependencies?

Count **only reads**. Give a binding b rank zero if there is
no lookup strictly between its push and its pop. Otherwise
put

    r(b) = 1 + max { r(a) : a is read during this wait of b }.

Read means an actual lookup of the binding, regardless of which
earlier push put it on the path. The source of a read has already
popped. Thus this definition uses finite earlier data and gives
a natural number. Neither the number of stacked arguments nor
the number of times one binding is read counts as a long chain.

**Bound.** Take D to be the maximum syntax depth of the one
finite source term of the walk, in edges, including any code
under binders. Set

    D₀ = D,          Dₖ₊₁ = 2^(Dₖ+1) − 2.

Order B by push time. Every consecutive run in B all of whose
members have rank at most k has length at most Dₖ. This works
at any fixed level with the source at that level. In particular
each fixed threshold is exceeded with bounded gaps in B. There
is no requirement on the intervening visits outside B.

This forces long paths of actual reads and many translations
of the same path in a single comparison. A contradiction to
such translations would give the open power cover by the
[free-label test](cover-test.md#4-testing-the-free-label).
Counting the solutions after covering would still be needed.
Neither step is claimed here.

## 1. Two facts about syntax

Use the unshared walk of [the preceding note](binding-order.md).
Number visits from zero. The visit after a lookup of b is a
child of the push b. All other visits after the initial one are
children of their immediate temporal predecessors. A selected
child at an inspection is reached directly, without a new push.
A neutral at a binder opening can be represented by its
variable occurrence.

Each edge in this tree descends one edge in the original syntax.
In particular its depth is at most D. Many children can use
the same operand address. The push of b and the pop binding it
need not be on one branch of this tree.

* **Scope.** Every lookup of b is a descendant of the pop of b.
  The pop introduces that particular environment entry. It can
  be passed on by moving to a body, taking an operator or a
  chosen child, or entering an operand saved with that entry.
  These are exactly the tree edges. A later binding can shadow
  the entry, but cannot create that identity elsewhere.
* **Successive members.** For consecutive b,c in B the push of c
  is a descendant of the pop of b. In fact the operand at c has
  a raw variable reference to b, free relative to that operand.

For the second assertion take a sufficiently late chosen stop z.
By [the selection rule](binding-order.md#3-infinitely-many-transfers-of-the-same-occurrences)
both intervals from push to selected lookup carry z, with times

    push b < pop b < push c < pop c < use c < use b.

No other selected interval lies between them by inclusion.
Such an interval must start between the two pushes and end
after the selected use of c. There are finitely many intervening
pushes. Those outside B have either no selection or a constant
one on the tail, and the use of c can be taken later than all
those constants.

Recall the [lexical path description](../threaded-arguments.md#2-the-selected-lookup).
Go back from the variable at the selected use of b to its pop
in the visit tree. A step to the preceding visit simply retraces
a body, operator or chosen child. A step from an entered operand
to its push skips the entire transfer to that entry. These
skipped transfers are exactly the immediate child intervals
of b for z. Indeed while tracing to the variable, an intervening
lookup with the mark in the operator supplies that very entry.
Following its saved operand back goes to its push and skips all
transfers nested in that one. If the mark was in a pending
argument, the backwards traversal jumps over the wait at that
argument's pop. This is the backwards substitution rule for the
same occurrence, also across choices of children at stops.
Thus the path uses the operand edge at c. Everything from that
edge down to the variable is literal syntax of the operand,
even when there are more operand edges on the path.

The same fact holds for consecutive immediate nestings on the
path to one fixed target. The argument does not infer a raw
reference to every enclosing transfer. For example take Y to be
an application of free variables and run

    (λs.(λb.s b) Y) (λa.(λc.c) a).

The selected transfers to Y for b, a and c nest in that order.
The operand of c refers directly to a. It lies in the code
supplied by s, outside the body binding b. Skipping a would
make the scope assertion false.

## 2. Change the tree, keeping the visits

Leave the schedule untouched. In particular there is no attempt
to contract a redex globally if it is inspected elsewhere. In
tree Tₖ change the parent of the visit after a lookup i of b to
i itself whenever r(b) < k. Keep every other parent as before.
Thus T₀ is the original tree. We prove by induction that

1. every ancestor relation in T₀ still holds in Tₖ,
2. Tₖ has depth at most Dₖ.

Here and below ancestry permits equality. Consider the move
from k to k+1 at a lookup i of a rank k binding b. Write p
for its push time. Between that push and its pop, every lookup
reads a binding of smaller rank. The other steps are already
chronological edges. Therefore in Tₖ

    p → p+1 → … → pop b.

By scope and induction the lookup i is descended from that pop.
So i is in the subtree through the ordinary child p+1. The
child i+1, previously attached at p as an operand entry, now
attaches at i. The new parent is a descendant of the old one.
This holds for all changes at once. For a formal induction in
time, every old ancestor of the new parent has already been
retained, since the parent has earlier time. In particular the
old parent and all its ancestors still precede the child in
the new tree.

For the depth bound use binary words for Tₖ. Label each edge
to an immediate temporal successor L and each other edge R.
The words have length at most Dₖ. Order words by preorder,
a prefix first, with L before R. An unchanged edge increases
this order. Every new edge does as well. If the word at p
was w, the old word at i starts with wL and the old word at
i+1 is wR. Equal words on different visits cause no problem.
Along any one path in the new tree the old words increase
strictly. There are at most 2^(Dₖ+1) − 1 words, giving the
claimed bound in edges.

Now take a consecutive run as in the statement. In Tₖ each
push in that run reaches its own pop by a positive path, since
all lookups in its wait have smaller rank than k or the wait
has no lookups. Each such pop reaches the next push by §1 and
preserved ancestry. The length of the resulting path is at
least the length of the run. This proves the bound.

This proof works unchanged for any list with the lexical links
of §1, even without the comparison. It allows unrelated calls
and arbitrary delayed access to earlier saved code.

## 3. What the one comparison must now do

Use the two fixed reductions p and q and their matching h from
[binding order](binding-order.md#1-dependencies-in-one-comparison).
Let c be the larger length of these reductions, or one if
both are empty. Write a → b in this section only if there is
a **lookup** of a strictly in b's wait.

A path of length r ending at b loses at most c initial edges
when moved by h, provided r ≥ c. Indeed the vertex after c
edges survives p, since its deletion would require at least
c+1 successive contractions along the path. The remaining
vertices survive and their actual reads in the respective
waits match. This gives a path of length r−c ending at h(b).
The inverse uses q. This also proves that the ranks of
neighbors under h differ by at most c. When a rank is below
c the corresponding lower bound is automatic.

Fix any positive integers m and s. In **every** block of

    D_{mc+s−1} + 1

consecutive B births there is a binding b with a path of
length at least mc+s ending there. Keep its final s edges.
All 2m+1 translations by h from −m through m of this suffix
exist. Indeed the discarded prefix pays c edges at each move
in either direction. They give 2m+1 vertex-disjoint paths of
s reads each. The vertices at each position occupy consecutive
places in one row. Distinct positions belong to different
rows by the antichain property. None of the participating
vertices is fixed. All terminal vertices hʲ(b)
belong to B in b's segment. Only b has to lie in the stated
block. The earlier vertices supplying the paths need not be
in B.

In particular it is not enough to build large moving groups
once, or even to arrange large groups at rare places in B.
At each fixed size the intervening runs without such paths
have a uniform bound. This bound can be very large.

## 4. A control on the strength of the conclusion

It is important that the members be consecutive, and that
the bound depend on the program. Modify the [countdown](binding-order.md#even-one-nested-family-carrying-all-later-displays)
only at its positive step. In the body of λl replace

    r r n l (λy.a y)

by a sequence of k local bindings followed by a call. Write
b₀ for a, and bind in increasing order

    bᵢ = λy.bᵢ₋₁ y        for 1 ≤ i ≤ k,
    body = r r n l (λy.bₖ y).

Each binding is a literal (λbᵢ.body) value. Use the same
modified program in both copies of the initial self-application.
No eta conversion is used. Each new b push is immediately
followed by its pop and has rank zero. At each subsequent display,
including the display of this stage, the accumulated function
passes its single argument backwards through all these bindings.
Each carries the displayed f by a different lookup every time.
The earlier a values also keep carrying f. Thus even a single
program with k positive has arbitrarily many rank-zero members
if we omit the intervening ones.

For k ≥ 2 delete the first binding in each copy and reduce the
resulting application under the next λy. On the other side
delete the last binding in each copy and reduce under the final
λy. Both give exactly the version with k−1 bindings up to
renaming. In every group of k the matching shifts the surviving
bindings by one. This is one fixed comparison on the program,
giving such groups over and over. But the recursive r calls
are unchanged. In each recursive call the lookup of r in r r
lies inside the next r wait and also inside the wait for the next
a. These bindings of r thus supply arbitrarily long paths ending in a.
They match themselves. This control does not give the required
walk without fixed bundles.

## Checks and limit

Run `python3.12 -IB experiments/resolution/binding_suppliers.py`.
The [script](../../experiments/resolution/binding_suppliers.py)
compares marked substitution with the environment calculation,
computes the ranks from pending stacks and independently from
the contents of each wait, and checks the tree changes by
explicit words. It compares the predicted surviving events of both
reductions against a fresh run at the smaller size. With k = 1, 2, 3, 5, 8 through stages
1, 2, 4, 6 it checks 20 comparisons, 175 groups including
singletons, and 14,651 matched visits. The instrumented run
also keeps 85 extra events for the heads f, one per display.
They subdivide edges or add a final leaf, so depths in the log
may exceed depths in the walk stopping at the application.
Independent checks repeated all 20 cases at the literal stops
and tested the actual beta paths in 87 cases. These are
finite checks.

The [Lean input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8042753390)
proves the ancestry and height steps and the final bound under
the scope, wait and lexical link hypotheses. It uses an
infinite sequence of visit indices, with parent i for visit
i+1 except at lookups. It does not derive the hypotheses from
lambda syntax or prove the counting claim. Two [review inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8043063485)
test the lexical link under the environment and selection
rules, and the translations under the comparison hypotheses.

The next question is whether a single pair of reductions can
provide the translated paths of §3 without fixed bindings
anywhere on the walk. The bound by itself does not forbid
such paths.
