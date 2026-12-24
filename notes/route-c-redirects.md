# Choice from syntax versus choice by a closed term

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7895914446) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/redirects.py)

**Ordinary argument in pure λβ.** For each m ≥ 2 there is a computably
enumerable set A of actual closed β-classes closed under **ordinary
application** with the following properties.

* Exactly m members satisfy x x = x. Between two of them a change at
  one leaf of a full binary application tree survives at every depth
  for some addresses, but along no computable infinite path.
* Every computably presented countable system of assignments using
  application and parameters in A has a solution in A. A single
  algorithm returns closed representatives, given the presentation
  and the requested variable. Parameters can be given by ordinary
  closed texts in the promised classes.
* For the single equation **y = y (y x)** no finite family of closed
  programs H suffices to supply such a y as H x for each x in A.
  There is a computable sequence of inputs defeating each finite
  family at all sufficiently late indices.

This separates three tests. Even effective recursive choice with
actual β equations can miss the full count. Selection by λ-terms
on the values is a stronger requirement here. The ambient operator
λx.x x has infinitely many fixed classes already by taking m
arbitrarily large. No upper bound on all closed solutions follows.

## Collapse at a track, then compare at a common depth

Use the [binary shift space K](route-c-colours.md#a-language-with-a-free-track)
and left shift S. Its two-sided tracks interleave a member of K₀
with arbitrary bits, either phase. It has no computable right ray.
Nonoccurring finite words are enumerable. Every nonempty set in K
determined by a finite window and closed under S is all of K.

Start with m distinct absorbing terminals 0,…,m−1. Each other name
is a nullary program. Its first instruction, if returned, is either
an alias of any name or a row with two successor names. Use a total
numbering with disjoint terminal and program codes. Ill-formed replies
count as silence. Identify names whose forward alias paths meet,
including at their starts. This is an equivalence by determinism,
enumerable by finite paths. A class reaches at most one actual row
or terminal. Terminals have both edges to themselves.

Complete each unresolved class u with a private chain u = u₀,u₁,…
of distinct states, both edges from uᵢ going to uᵢ₊₁. This includes
endless aliasing. The positive-index states are semantic auxiliaries
only. Write q·w for following a word of bits in this graph.

A section is a table h on a finite number of past bits of t ∈ K
satisfying h(St) = h(t)·t₀. A section meeting a terminal is constant
there by the window property. None can meet a private chain, since
its forward values would be infinite. At t identify 0 with **all**
h(t) for sections avoiding the terminals. Write ≡ₜ for this single
block with all remaining states singleton. This identification
respects the next edge from t to St.

Declare q ~ r if for some d ≥ 0 and every t ∈ K,

    q·w ≡_{Sᵈt} r·w,      w = t₀…t_{d−1}.

One can increase d. Hence this is an equivalence. Making a fresh row
with edges q,r defines a computable product q r on names. It respects
~ by testing one level later. Every actual row thus equals the product
of its two successors.

**Why ~ is enumerable on names.** Certify paths only through actual
rows and terminals. Stop early on alias equality. Otherwise at depth d
use alias equality or the block at the shifted track. Section tables
can be certified by finite data. On each relevant word supply proofs
of the row instructions and successor equalities, or a certificate of
nonoccurrence. Use only nonterminal row classes for a collapsing table.
Values on absent words can be ignored. Checking a finite family of such
tables and a depth comparison uses a common finite window. For
completeness, if two runs meet at an auxiliary state, they entered the
same chain at the same time and could stop then. In successful
comparisons through a section, the witnessing tables also work in a
neighborhood determined by finitely many bits. Compactness gives a finite
subcover. No test for permanent silence or a live word is required.

## Exactly the named idempotents

The terminals are distinct by the pointwise rule. Suppose q q ~ q.
Take witness depth d ≥ 1. Run q on the last d−1 past bits to form h(t).
The comparison says h(t)·t₀ ≡_{St} h(St). For this argument work in
the finite set reachable from q in at most d steps. For each state
the set of tracks where it is identified with 0 is open. To use a
finite window, keep just the **finitely many** collapsing sections
in a compactness certificate for this comparison. Their pointwise
identifications still propagate, and h still obeys the displayed
comparison in this smaller quotient.

Now the set where h equals a given terminal modulo that quotient
is a forward-closed finite-window set. If nonempty it is all of K,
giving q ~ that terminal at depth d−1. Otherwise the comparison is
literal everywhere. Then h itself is an unnamed section, so the full
rule gives q ~ 0. This last step explains why collapsing only
constant rows would not work.

Label the leaves at depth n by terminals. Compare two such trees on
all live words of length n. Agreement suffices at that depth. A
disagreement persists forever along a two-sided extension because
different terminals never merge. This proves the path assertion.

## Solving assignments

Use the [normal application embedding](route-c-algebra.md#a-normal-implementation)
of the numbered quotient just constructed. Write E(q) for its computable
representatives. They satisfy E(q) E(r) = E(q r) and reflect equality.
Let A be the image. No extra constructors are needed inside A.

Allow one finite right side per variable, made of applications,
variables and parameters. A program enumerates them, with at most one
assignment per variable. Flatten with separate names for subexpressions.
For each variable or subexpression output a program name whose instruction
waits for its assignment. For an application return the two child names.
For a reference return an alias. For a parameter search the enumeration
of β proofs for equality with some E(q), then alias q. Unassigned
variables need no instruction. The printer of these names is total
by numerical self-reference. It inserts the printer index and address
without executing the instruction. Thus the algorithm returns E of
the requested name even before the corresponding equation appears.
Every enumerated equation holds by the alias and product laws.
The ordinary compiler evaluating closed syntax by bracket abstraction
also gives a λ-program on **numerical codes** for this procedure.

## What a closed program can return in this embedding

Here is a general fact about the normal embedding of **any** numbered
magma (a set with a binary operation) as above. For every closed H there is a finite list of binary
product expressions P in a variable and internal constants such that

    H E(i) = E(j)   implies   j = P(i) for some expression on the list.

The list need not be computed from H. The assertion concerns only
internal results. We detail the argument because H may carry arbitrary
external constants and need not act internally on other inputs.

Recall [the notation and three comparison facts](route-c-algebra.md#a-normal-implementation).
E(i) = T(d(i)), with d(i) = J(A(i)). Products are printed by linking
C(d(i),E(j)) to A(i j). Put W(p,z) = J(C(p,z)).
We need three consequences. All comparisons may keep names free.

1. T(p) = T(p′) gives p = p′ by strict cancellation.
2. If a finished state p equals W(u,z) for a fresh variable argument
   z (fresh for u and all prints), some payload in p is C(p′,q)
   with p′ = u and q = z. Score the β-class of C(u,z) by one and
   every other class by zero. No print has this class. Likewise
   W(u,z) cannot equal d(i). In particular equality of W(r,s)
   with W(u,z) implies r = u and s = z.
3. If a finished state p equals d(j), some payload is A(n) for n
   representing j, or C(p′,q) with p′ = d(a), q = E(b), a b = j.
   Score one on the β-classes of all such prints and zero elsewhere.
   The two ends of every link have the same score by reflection,
   tag separation and compatibility of multiplication. In the forest
   calculation use that common score as the credit subtracted per
   added child. The total is one, so some old payload scores one.
   In particular W(r,s) = d(j) forces r = d(a), s = E(b), a b = j.

Here the single-payload tags A,C are those of the embedding. The score
is a proof device, requiring no decision of the set of positive classes.
In 2 and 3 take the finished states at the start of the comparison,
before any new prints are added.

If H never returns an internal value on an internal argument, take
the empty list. Otherwise join one H E(i₀) to its answer and continue
to a clean display. By [open recovery](route-c-algebra.md#recovering-an-open-expression),
H v reduces to a finite extended display with v free. Its forms are
variables, binders, T(p) with recursively displayed argument fields,
and calls v U₁…Uₖ with extended displays as arguments. This recovery
is where the particular normal implementation matters.

To extract the finite list, read a display filled at v by E(i) against
E(j) applied to a list of distinct fresh variables. Equivalently the
target is T of d(j) wrapped by W once per variable, in order.
Allow the display to use these variables. Start with the empty list.

* At an abstraction apply both sides to a new variable and read the
  body with one more target argument. A plain variable cannot equal a
  T output since that output reaches a binder.
* At T(p) cancel T. For each target variable in reverse order use 2,
  continuing in the first state of a selected C payload. When none
  remain use 3. A numeral gives a constant expression. A product
  gives the product of the lists read from its first state against
  d(a) and second display against E(b), both with no target arguments.
  Previously opened names can stay free in these subcomparisons.
* For a v call, its value is T of d(i) wrapped once per argument.
  Peel target variables and call arguments together by 2. If the
  arguments run out first equality is impossible. With no target
  variables left, peel remaining call arguments from the right by 3.
  Each must represent an internal value. Read its subdisplay with
  empty target list. Starting from the input variable, apply those
  expressions in the original order. With no operands d(i) = d(j)
  means i = j.

Branch over all eligible syntactic payload positions, ignoring equality
tests when forming the list. Products combine the two finite lists in
all ways. Every descent uses a proper subdescription or peels a wrapper.
This proves the finite bound without assuming any uniform choice of
the matching payload.

## A single assignment defeating all finite lists

For n ≥ 2 take input xₙ at phase zero of an n-cycle of literal rows
advancing the phase on either bit. Use distinct program names in
disjoint blocks. No section can enter one of these cycles. Otherwise
it stays there everywhere by the window property. Its phase advances
by one on each shift. On a track with the first parity in K₀, vary
the free parity outside the finite window, then shift an even multiple
of n past the window. Thus at one first track the phase is constant
over **every** opposite track. Choose any opposite track in K₀ and
repeat with the parities reversed. This makes the phase constant for
all first tracks at that shifted opposite track. Varying the chosen
opposite track over K₀ gives the same phase throughout that component
by surjectivity. One shift gives a different phase on the other
component, impossible on their nonempty intersection. Thus distinct
cycles and distinct phases of each remain separate at every track.

A product expression P(x) is a finite binary tree. Follow one infinite
track with the free bits all zero and the other parity in K₀. It has
no 11. At depth l the tree reaches a leaf, either x or a constant.
Pick a later 1 on the K₀ parity and change the following free bit to 1.
Such ones occur arbitrarily late since no right ray of K₀ is computable.
The new track t is live and the first 11 ends at length r > l.

For a solution y of y = y (y x), reading 0 or 10 restarts y and
reading 11 gives x. Before the first 11 this parsing reaches that
pair if the run of ones starts there, as it does here. Unfold r
levels, leaving each x as a leaf when first reached. On t the result
therefore reaches x at r. If y = P(xₙ) in the quotient, advance the
comparison to any common witness depth ≥ r along t.

* A variable leaf advances the n-cycle by r−l extra steps. This
  is impossible for n > r−l.
* A constant leaf gives the same run independently of n. At most one
  cycle can match it. For two matches take the larger witness depth
  and use transitivity at that same shifted track.

Thus each expression works for only finitely many indices. The finite
list result proves the assertion for arbitrary closed programs.

## Scope

The [earlier obstruction](route-c-windows.md) was specific to the
chosen operation and the required machine readings. Here the pointwise
collapse changes the operation being represented. Even countable choice
from codes cannot replace a selection principle on actual inputs.
The usual fixed point combinator applied to λy.y (y x) always gives a
solution, so it must leave A on all sufficiently late cycle inputs.
There is no proof here that these outside solutions are new fixed
points of any proposed finite example.

Run `python3.12 -B -W error experiments/route-c/redirects.py`. The
checks concern finite cases only. The unresolved global issue is how to
force distinct answers for one arbitrary F from two of its fixed points.
