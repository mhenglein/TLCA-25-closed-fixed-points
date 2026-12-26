# Every minimal choice is fixed by the original matching

26 December 2026. [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8092490843) at
`46d4d0965f0f30498803c1fb8d3fd3cca09d6f7f`.
[Finite checks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8092692056) ·
[Review and reproduction](../../reviews/fixed-choices.md).

**Update, 26 December 2026.** The [walk theorem](nonfixed-walk.md) rules out the assumed nonfixed comparison. It uses all ordinary visits and does not require the minimal-choice theorem here. The resulting [count under a cover](root-cover.md#6-the-remaining-count) remains open.

## 1. What changes

In the walk of [binding order §2](binding-order.md#2-one-walk-with-no-fixed-bundles)
suppose the two inert fillings collide and the open term has no
root-active cover. Let h be the order matching of that walk. It fixes
the stops and moves every ordinary visit on which it is defined.
A minimal choice G records lookups, including those from which one can
reach bindings repeatedly used on the way to late marks.

**Claim.** For every such G the [action of h](binding-choices.md#5-the-action-of-the-matching)
satisfies hG = G. This holds for h itself. In particular
[the common target argument](binding-choices.md#6-a-power-preserving-g)
applies with exponent one to each choice. Given a prescribed finite
number of translates in both directions, the trees can be chosen so
that every finite subset of their branching vertices together carries
a common late target. The target can depend on the subset.

Here is the obstruction to moving G. Its read ancestry R and that of
a different choice intersect in only finitely many pushes. Yet for
arbitrarily late pushes a we will have both a and h(a) in R. The
difficulty is that a mark at a push in R can cut right through a pair
of matched visits. We first use marks that cut no lookup pair. Then
we show how to keep two particular uses when the cut moves inside.

## 2. Which changes have to match?

A cut t precedes visit t. A binding b has push p(b), pop l(b) and
one actual lookup for each use of the stored argument. Write o(x)
for the binding used at x. Let S(x,t) be one if the transfer through
x is selected for t and zero otherwise. At a variable the mark is
on the reference, before entering the operand. Use the
[history convention and equations](binding-choices.md#1-keeping-the-positions-of-variables)
also at non-surviving visits. In particular

    [x < t] = S(x,t) + sum of S(y,t) over y with p(o(y)) < x < l(o(y)).     (1)

Call these y successors of x. Each y is later, so only a finite
prefix matters. An edge x to y reads o(x) while o(y) is pending.

* **Alignment.** Cuts s and t are aligned if for every matched lookup
  x we have x < s exactly when h(x) < t. Then S(x,s) = S(h(x),t)
  for every matched x. Indeed every pending slot at x matches and
  [entire bundles](binding-order.md#1-dependencies-in-one-comparison)
  match, including all their uses. The successor lists thus correspond
  in both directions. Solve (1) on the paired prefixes from last to
  first. In particular the cuts just before corresponding events
  align, as do the cuts just after. Neither cut in the general
  statement needs to be a surviving event.
* **Support.** If the bit for x changes between s and t with s < t,
  follow successors with different bits until reaching a lookup in
  [s,t). Equation (1) supplies such a successor while the two left
  sides agree. Times increase and are bounded by t. The path can
  have length zero. For a single event this shows that every jump
  of a matched bit occurs at a matched lookup. By alignment its
  partner jumps the same way, and conversely. For the wait from
  p(b) to l(b) the last lookup reads into b. Thus a change across
  this wait gives a **positive** path of reads to b starting with
  that exact x, even in the direct case. If x survives on one
  side then b survives there too.
* **Nesting.** Suppose x < y are selected together at some mark and
  both owners were pushed before x. The two transfer intervals
  overlap, hence the later use y encloses x. In the
  [forest of selections](first-choice.md#2-two-kinds-of-difference)
  the children under y are determined by the actual path from its
  binding pop to y, recursively. They are the same whenever y is
  selected. Consequently S(y,t) ≤ S(x,t) at **every** cut t.
  Also p(o(y)) < p(o(x)). Birth order alone would not give reverse
  use order. In I (I I), with I the identity, the two identity
  calls are selected together at the final I and have disjoint
  intervals.

## 3. Sampling at bindings whose uses vary

Take any sequence of visits tending to infinity. Thin it so that for
each binding the selected use is eventually absent, eventually one
specific lookup, or tends to infinity. This is possible by successively
taking subsequences for the countably many bindings and diagonalizing.
Call the last set of bindings **varying**. Further subsequences preserve
this set. We use three facts about it.

1. Its pushes are unbounded. Cut the walk at an empty-stack segment
   boundary beyond any proposed bound. Inline the finitely many
   older allocations, in order of dependence, retaining the unary
   references of §2. An old lookup now descends to a child. For a new
   lookup all pending frames are new, so (1) for the new uses is
   unchanged. The resulting tree of visits has finite height in this
   finite syntax. Infinitely many distinct marks require infinitely
   many different operand entries below some new push on their paths.
   Each is a selected use for its mark. Convergence puts that owner
   in the varying set. This is [the suffix argument](binding-trees.md#2-which-reads-to-retain)
   with [variable positions retained](binding-choices.md#4-which-intervals-can-be-skipped).
2. In birth order, consecutive varying bindings b,c have disjoint
   waits and p(c) is a lexical descendant of l(b). Indeed choose a
   late common mark with both uses later than all the eventually
   constant uses of the finitely many intervening owners. The two
   transfers are immediately nested. In the forest of §2 the push
   of c is then on the path from the pop of b to its selected use.
   This is the [successive members argument](binding-suppliers.md#1-two-facts-about-syntax).
3. There are arbitrarily high read ranks, by the
   [bounded run argument](binding-suppliers.md#2-change-the-tree-keeping-the-visits)
   applied to these lexical links. Rank counts edges of a longest
   read path **ending** at the binding. Let c be the larger number
   of single contractions on the two comparison paths, at least
   one. Rank at least c guarantees survival on both paths. Each
   move loses at most c ranks, since the path after its first c
   edges survives and is transported. All moves preserve the finite
   segment of each event.

Now suppose the sequence consists of **invariant cuts**, meaning
cuts aligned with themselves on lookup positions. Write B for its
varying set. Alignment and transport of whole bundles imply that
B is closed under h and its inverse wherever defined. Use times
still tend to infinity because segments are finite and preserved.

Write b₀,b₁,… for B in birth order. Sample at tᵢ = p(bᵢ).
For any use x with p(o(x)) < l(bᵢ),

    S(x,l(bᵢ)) = S(x,tᵢ₊₁).                                               (2)

Indeed follow the lexical path of fact 2. A chronological descent
without a lookup preserves the history. On an operand edge from a
push d the entered root keeps the history at p(d), adding its
entering lookup and possibly stamps from owners born after l(d),
by the forward rule in [binding choices §1](binding-choices.md#1-keeping-the-positions-of-variables).
Here d itself was pushed after l(bᵢ). Thus no such edge changes
the indicated old bit. This concerns the endpoints only.

Fix x and h(x). Start the samples at a sufficiently late segment,
past both births. Match indices i and j when h(bᵢ) = bⱼ. For
F(i) = S(x,tᵢ), G(j) = S(h(x),tⱼ), the following hold.

* A change F(i) ≠ F(i+1) needs a matched source i, by (2)
  and support at the wait of bᵢ. The reverse holds for G.
* Matched i,j have F(i) = G(j) and F(i+1) = G(j+1), by
  alignment before the two pushes and at their pops, then (2).

In particular, at the index r of the **first B push** in any
sufficiently late segment containing one, F(r) = G(r). Take the
first matched B source and first matched B image at or after r.
They exist by fact 3 and correspond by order and preservation
of segments. The skipped positions on either side cannot change
the respective bit. This argument works for every pair of uses
of the two fixed owners once past their births. It does not
identify the first B push with the start of the actual segment.

## 4. Both directions occur in B

Keep this same B. Thin the first B pushes of successive nonempty
B segments to convergence, obtaining an auxiliary varying set D.
By §3 choose d in D with a move to h(d). D need not be B.
At all sufficiently late samples the selected uses of d and h(d)
correspond by the last paragraph of §3.

After any proposed cutoff, choose three of these samples as follows.
Take the first after both births, the middle so late that its
selected use x of d lies in a segment strictly after the first
sample, and the last with a different selected use of d. The
partner h(x) is in the same segment as x. The bits for this
**fixed pair** at the three samples are

    (0,0)     (1,1)     (0,0).

Here we used uniqueness of a selected use per owner. Orient the
matching for the moment from the earlier use to the later, taking
its inverse if necessary. Write F for the earlier bit, G for the
later. At all the intervening cuts G ≤ F by nesting. The two
intervals of B waits between samples each consist of whole B
segments. Thus all changes within each interval have their mates
in the same interval. A shorter interval could lose a mate.

On the first interval the first gain of F must precede the first
gain of G. Otherwise G would be one while F is zero, or both
would change together. The latter is impossible since first changes
pair in order and no B push is fixed. Similarly on the second
interval the first loss of G precedes the first loss of F. The
corresponding pushes in B therefore move in **both directions**,
arbitrarily late. Reversing the temporary orientation if necessary
preserves this conclusion.

In fact for any fixed w ≥ 2 choose d of rank at least (w−1)c.
The w successive translates starting at d exist and are strictly
ordered. Their uses at the middle sample are likewise successive
translates, in reverse birth order. Apply the argument to adjacent
uses at the same three samples. Each first change for a shared use
is the very same wait in both comparisons. This gives w consecutive
members of a row in B in each direction. Width two suffices below.

## 5. Returning to the original visits

Start again with **any** convergent escaping sequence, with varying
set V. We show that V contains pairs a,h(a) arbitrarily late.
If infinitely many visits are invariant, take those and use §4.
Otherwise consider the closed intervals of event positions between
each lookup and its mate. Each connected component lies in a single
finite segment. All arrows within it point the same way. Indeed two
oppositely directed intervals with increasing sources and increasing
images are disjoint.

Thin to visits splitting a pair in components of one direction,
in strictly increasing segments. Let L be the cut just before the
first lookup in each component. These are invariant, and still
escape. Thin them to convergence. Suppose the components point
right. From §4 at L take a pair a,h(a) whose pushes move left,
beyond any requested birth cutoff. At all sufficiently late L
their corresponding selected uses lie after both birth segments.
They move **right**, by nesting. Let F and G again denote the
earlier and later use bits, now at ordinary cuts. Both are one
at L.

Within the component every change of either bit is paired by §2.
The mate stays in that component. A first loss of G would have
an earlier paired loss of F, impossible since G ≤ F until then.
Both bits therefore stay one right through the desired visit.
For leftward components reverse h throughout this argument.
The uses at L tend to infinity and these are the same uses
retained at the original visits. Hence both owners are in V
by convergence. No closure of the whole of V under h has been
assumed or proved.

## 6. The minimal choice and the remaining test

Fix any minimal choice G and its read ancestry R. Take an
increasing sequence of R pushes and thin it to convergence.
By [reconstruction (3)](binding-choices.md#3-what-is-intrinsic-to-a-choice)
every varying owner is in E, the owners with infinitely many
uses in G, and E ⊆ R. Thus §5 gives arbitrarily late pairs
a,h(a) in R. By [transport](binding-choices.md#5-the-action-of-the-matching)
h(a) also belongs to the read ancestry of hG. The two ancestries
share infinitely many pushes. Reconstruction on a sequence of
those common pushes gives hG = G.

This rules out changes of minimal choice, including infinite
orbits. It neither singles out one minimal choice nor fixes any
ordinary event. The [rotation with many choices](binding-choices.md#9-there-can-be-arbitrarily-many-choices-without-the-matching)
has fixed controller positions. The [covered control](rounds-test.md)
can keep presenting a candidate binder without supplying it.
Neither supplies the hypotheses of this walk. For the
[prescribed comparison](prescribed.md) a remaining task is to
show that the actual two uses of a supplied argument carry the
distinguished free label, or to exhibit how the label escapes
them. Fixing G by itself does not identify those occurrences.
